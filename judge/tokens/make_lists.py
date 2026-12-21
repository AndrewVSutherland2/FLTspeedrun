#!/usr/bin/env python3
"""
make_lists.py base SYNTAX.json [SYNTAX.json ...] -- writes base_tokens.txt, base_atoms.txt and
    base_words.txt (next to this file) from the dumps of DumpSyntax.lean.  The first dump is that
    of all modules of judge/base/modules.txt imported at once; the others are those of the
    importable modules of the base that cannot be imported together with them (the main modules of
    the toolchain's executables, and Mathlib's cache tool), each imported alone.  Their token
    tables must hold no atom that the first one lacks, because the lexer of flttokens.py takes its
    symbols from base_tokens.txt.
Run by make_lists.sh, which says how the inputs are made.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from flttokens import is_word


def unescape(s):
    """Lean prints a token that is not an identifier as a quoted name component."""
    if len(s) >= 2 and s[0] == chr(0xab) and s[-1] == chr(0xbb):
        return s[1:-1]
    return s


# Names that Lean's parsing tables use for classes of tokens rather than for keywords: a
# parser that starts with an identifier is filed under "ident", and so on.
PSEUDO_TOKENS = {"ident", "num", "str", "char", "scientific", "name", "fieldIdx", "interpolatedStr", "hygieneInfo"}


def word_like(a):
    """A word-like atom: it contains a letter (any Unicode letter) or begins with a number sign."""
    return a.startswith("#") or any(c.isalpha() for c in a)


def main():
    if len(sys.argv) < 3 or sys.argv[1] != "base":
        sys.exit("usage: make_lists.py base SYNTAX.json [SYNTAX.json ...]")
    dumps = [json.load(open(p, encoding="utf-8")) for p in sys.argv[2:]]
    d = dumps[0]
    head = ("# Produced by judge/tokens/make_lists.sh from the frozen base: Lean %s\n"
            "# (commit %s) with all %d modules of\n"
            "# judge/base/modules.txt imported at once and every scoped syntax activated%s.\n"
            % (d["lean_version"], d["lean_githash"], d["modules"],
               ", and the %d other\n# importable modules of the base (%s),\n# each set imported on its own"
               % (sum(x["modules"] for x in dumps[1:]), ", ".join(sorted(set(
                   m.split(".")[0] for x in dumps[1:] for m in x["module_names"])))) if dumps[1:] else ""))
    toks = sorted(set(d["tokens"]))
    for x in dumps[1:]:
        extra = sorted(set(x["tokens"]) - set(toks))
        if extra:
            sys.exit("make_lists.py: modules %s add atoms to the token table: %s" % (x["module_names"][:3], extra[:10]))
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
    # The vocabulary: every atom of the token table, every leading and trailing keyword of the
    # parsing table of every syntax category (term, command, tactic, conv, attr, level, prio, prec,
    # binderPred, doElem, the categories of grind, Aesop, ProofWidgets ... and the scoped ones),
    # which holds the keywords that are not reserved (tactic names, ...), and every registered
    # attribute, in all the dumps; the word-like ones are base_words.txt.
    where = {}
    for x in dumps:
        for t in x["tokens"]:
            where.setdefault(t, set()).add("token")
        for cat, c in x["categories"].items():
            for k in c["leading"] + c["trailing"]:
                k = unescape(k)
                if k not in PSEUDO_TOKENS:
                    where.setdefault(k, set()).add(cat)
        # the registered attributes: most are written as a plain name in @[...] (the parser of
        # the simple attributes reads any identifier), so no table has them
        for k in x["attributes"]:
            if is_word(k):
                where.setdefault(k, set()).add("attribute")
    words = sorted(a for a in where if word_like(a))
    other = sorted(set(s.strip() for x in dumps for s, _ in x.get("syntax_symbols", []) if s.strip())
                   - set(where))
    with open(os.path.join(HERE, "base_words.txt"), "w", encoding="utf-8") as f:
        f.write("# base_words.txt -- the vocabulary of the frozen base: every word-like atom of its syntax.\n"
                "# Generated; do not edit.\n" + head +
                "# An atom is every token of the token table, every leading and trailing keyword of the\n"
                "# parsing table of every syntax category (scoped syntax included) and the name of every\n"
                "# registered attribute; it is word-like if it contains a letter or begins with a number sign.  Rule vocabulary of flttokens.py: such an\n"
                "# atom may occur outside the frozen files only if record 8 uses it (allowed_words.txt).\n"
                "# Not here: %d words of declared syntax that no table indexes because they never come first\n"
                "# (only, config, disch, ...), and the like words of the built-in parsers (generalizing, ...).\n"
                "# Columns (tab-separated): atom, where it is (token: in the token table; attribute: the name\n"
                "# of a registered attribute; otherwise the categories whose table has it as a keyword).\n" % len(other))
        for w in words:
            assert "\n" not in w and "\t" not in w and not w.startswith("# ")
            f.write("%s\t%s\n" % (w, ",".join(sorted(where[w]))))
    print("base_tokens.txt and base_atoms.txt: %d tokens (%d global); base_words.txt: %d word-like atoms "
          "(of %d atoms); %d symbols of declared syntax outside the tables"
          % (len(toks), len(glob), len(words), len(where), len(other)))


if __name__ == "__main__":
    main()
