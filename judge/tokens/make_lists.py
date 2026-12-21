#!/usr/bin/env python3
"""
make_lists.py base SYNTAX.json -- writes base_tokens.txt, base_atoms.txt and base_tactics.txt
    (next to this file) from the dump of DumpSyntax.lean.
make_lists.py allowed WORDS.json -- writes allowed_tactics.txt from the output of
    flttokens.py words --json (the keywords of base_tactics.txt that occur in record 0).
Both are run by make_lists.sh, which says how the inputs are made.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from flttokens import is_word


def unescape(s):
    """Lean prints a token that is not an identifier as a quoted name component."""
    if len(s) >= 2 and s[0] == "\u00ab" and s[-1] == "\u00bb":
        return s[1:-1]
    return s


# Names that Lean's parsing tables use for classes of tokens rather than for keywords: a
# parser that starts with an identifier is filed under "ident", and so on.
PSEUDO_TOKENS = {"ident", "num", "str", "char", "scientific", "name", "fieldIdx", "interpolatedStr", "hygieneInfo"}
VARIANTS = ["case'", "rfl'", "exacts"]     # harmless variants used by records 4 to 8


def keyword(t):
    """A tactic keyword: a word, or # followed by a word."""
    return t not in PSEUDO_TOKENS and (is_word(t) or (t.startswith("#") and is_word(t[1:])))


def allowed(words_json):
    occ = json.load(open(words_json, encoding="utf-8"))["occurring"]
    base = []
    with open(os.path.join(HERE, "base_tactics.txt"), encoding="utf-8") as f:
        for line in f:
            if line.strip() and not line.startswith("# "):
                base.append(line.split("\t")[0])
    with open(os.path.join(HERE, "allowed_tactics.txt"), "w", encoding="utf-8") as f:
        f.write("# allowed_tactics.txt -- rule 2 of the token board: the tactic keywords a submission may use.\n"
                "# Every other keyword of base_tactics.txt is banned: a file is refused if one occurs as a\n"
                "# token outside comments and string literals, whatever its role there.  Produced by\n"
                "# judge/tokens/make_lists.sh: the keywords of base_tactics.txt that occur as tokens in\n"
                "# OpenAI's original (record 0, tag main-0000, directory proof/), plus the variants\n"
                "# %s, which records 4 to 8 use.\n"
                "# Columns (tab-separated): keyword, occurrences as a token in record 0 or why it is listed.\n"
                % ", ".join(VARIANTS))
        for k in base:
            if k in occ:
                f.write("%s\t%d\n" % (k, occ[k]))
            elif k in VARIANTS:
                f.write("%s\tvariant used by records 4 to 8\n" % k)
    print("allowed_tactics.txt: %d keywords" % sum(1 for k in base if k in occ or k in VARIANTS))


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "allowed":
        return allowed(sys.argv[2])
    if len(sys.argv) != 3 or sys.argv[1] != "base":
        sys.exit("usage: make_lists.py base SYNTAX.json | make_lists.py allowed WORDS.json")
    d = json.load(open(sys.argv[2], encoding="utf-8"))
    head = ("# Produced by judge/tokens/make_lists.sh from the frozen base: Lean %s\n"
            "# (commit %s) with all %d modules of\n"
            "# judge/base/modules.txt imported at once and every scoped syntax activated.\n"
            % (d["lean_version"], d["lean_githash"], d["modules"]))
    toks = sorted(set(d["tokens"]))
    # where each atom is active: in every file that imports its module ("global"), or only after
    # "open" of one of the namespaces that declare it as scoped syntax
    scopes = {}
    for ns, ts in d["tokens_scoped"].items():
        for t in ts:
            scopes.setdefault(t, []).append(ns)
    glob = set(d["tokens_global"])
    assert set(toks) == glob | set(scopes), "the scoped and global tokens do not make up the table"
    with open(os.path.join(HERE, "base_atoms.txt"), "w", encoding="utf-8") as f:
        f.write("# base_atoms.txt -- every atom of the token table of the frozen base, and where it is active.\n"
                "# Generated; do not edit.\n" + head +
                "# The same atoms as base_tokens.txt.  Columns (tab-separated): atom, then \"global\" if a\n"
                "# file that imports the module declaring it has it without any open, else the namespaces\n"
                "# whose scoped syntax declares it (comma-separated): it is active only after open of one.\n"
                "# judge/tokens/audit_atoms.py reads this file and the allowed atoms for the argument that\n"
                "# Lean and flttokens.py read comments, strings and names alike (RULES.md, section 3).\n")
        for t in toks:
            f.write("%s\t%s\n" % (t, "global" if t in glob else ",".join(sorted(scopes[t]))))
    with open(os.path.join(HERE, "base_tokens.txt"), "w", encoding="utf-8") as f:
        f.write("# base_tokens.txt -- the token table of the frozen base.  Generated; do not edit.\n" + head +
                "# One token per line, in code point order.  flttokens.py takes its multi-character\n"
                "# symbols from here (tokens of two or more characters whose first character does not\n"
                "# start a name, a number, a string or a quoted name component) and uses the\n"
                "# word-shaped ones for statistics.\n")
        for t in toks:
            assert "\n" not in t and "\t" not in t and not t.startswith("# ")
            f.write(t + "\n")
    origin = {}                       # keyword -> categories, modules
    for cat in ("tactic", "conv"):
        c = d["categories"][cat]
        keys = [unescape(k) for k in c["leading"] + c["trailing"]]
        for k in keys:
            if keyword(k):
                origin.setdefault(k, [set(), set()])[0].add(cat)
        for kd in c["kind_list"]:
            first = kd["parser"].get("first")
            tks = first if isinstance(first, list) else first.get("opt", []) if isinstance(first, dict) else []
            for t in tks:
                if t in origin and cat in origin[t][0]:
                    origin[t][1].add(kd["module"])
    symbolic = sorted(set(unescape(k) for cat in ("tactic", "conv")
                          for k in d["categories"][cat]["leading"] + d["categories"][cat]["trailing"])
                      - set(origin) - PSEUDO_TOKENS)
    with open(os.path.join(HERE, "base_tactics.txt"), "w", encoding="utf-8") as f:
        f.write("# base_tactics.txt -- the tactic keywords of the frozen base.  Generated; do not edit.\n" + head +
                "# Every leading or trailing token of the parsing tables of the syntax categories tactic\n"
                "# and conv that is a word (a name start followed by name characters) or # followed by\n"
                "# a word, other than the names Lean uses for classes of tokens (ident).  Not listed,\n"
                "# because they are not words: %s\n"
                "# Columns (tab-separated): keyword, categories, modules that declare a parser with it.\n"
                % " ".join(symbolic))
        for k in sorted(origin):
            cats, mods = origin[k]
            f.write("%s\t%s\t%s\n" % (k, ",".join(sorted(cats)), ",".join(sorted(mods)) or "-"))
    print("base_tokens.txt and base_atoms.txt: %d tokens (%d global); base_tactics.txt: %d keywords"
          % (len(toks), len(glob), len(origin)))


if __name__ == "__main__":
    main()
