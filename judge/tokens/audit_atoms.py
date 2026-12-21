#!/usr/bin/env python3
"""
audit_atoms.py -- the audit of every atom that Lean's token table can hold in a file of
proof-tokens/: the atoms of the frozen base (base_atoms.txt, every scoped notation included)
and the atoms that a notation command of a submission may declare (allowed_atoms.txt).  The
rules layout, literal, notation and reading of flttokens.py rest on the facts checked here
(judge/README.md, "How Lean and the lexer agree").

  audit_atoms.py            prints the classes below and exits 1 if a fact does not hold

Facts:
  F1  no atom contains white space;
  F2  no atom contains a double quote or a guillemet;
  F3  no atom contains "-/"; the only atoms that contain "--" or "/-" are "/--" and "/-!", the
      tokens of doc comments, which begin with "/-";
  F4  every atom that contains a backquote begins with one, and is banned (a word of
      banned_words.txt, or a word of the vocabulary that record 8 does not use);
  F5  no allowed atom contains a single quote, a backquote, a backslash, a brace, "--" or "/-",
      and none begins with "/".
Classes, each covered by a rule and listed for information: atoms with a single quote (rule
literal), atoms that end in "-" or "/" (rule layout), atoms with a brace (rule literal: a string
may not contain one), atoms that are not names but contain a name character, among them those
that begin with a symbol and end with a name character (rule reading).
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import flttokens as ft


def load():
    base = {}
    for atom, scope in ft.read_list("base_atoms.txt", 2):
        base[atom] = scope
    return base, set(ft.read_list("allowed_atoms.txt"))


def classes(base, allowed):
    atoms = set(base) | allowed
    out = {
        "a single quote": sorted(a for a in atoms if "'" in a),
        "ends in - or /": sorted(a for a in atoms if a[-1] in "-/"),
        "a brace": sorted(a for a in atoms if "{" in a or "}" in a),
        "begins with a symbol, ends with a name character": sorted(
            a for a in atoms if not ft.is_id_first(a[0]) and ft.RE_ID_REST.match(a[-1]).end() == 1),
        "not a name, contains a name character": sorted(
            a for a in atoms if not ft.is_word(a) and any(ft.RE_ID_REST.match(c).end() == 1 for c in a)),
    }
    return out


def facts(base=None, allowed=None):
    """The facts that do not hold: a list of messages (empty if all hold)."""
    if base is None:
        base, allowed = load()
    R = ft.rules()
    atoms = set(base) | allowed
    bad = []
    for a in sorted(atoms):
        if any(c in ft.SPACE for c in a):
            bad.append("F1: %r contains white space" % a)
        if '"' in a or ft.OPEN_Q in a or ft.CLOSE_Q in a:
            bad.append("F2: %r contains a double quote or a guillemet" % a)
        if "-/" in a or (("--" in a or "/-" in a) and a not in ("/--", "/-!")):
            bad.append("F3: %r contains a comment marker" % a)
        if ft.BACKQUOTE in a and not (a.startswith(ft.BACKQUOTE) and (a in R.banned_words or a in R.banned_vocabulary)):
            bad.append("F4: %r contains a backquote" % a)
    for a in sorted(allowed):
        if any(c in a for c in "'\\{}" + ft.BACKQUOTE) or "--" in a or "/-" in a or a.startswith("/"):
            bad.append("F5: the allowed atom %r" % a)
    if set(base) != set(ft.read_list("base_tokens.txt")):
        bad.append("base_atoms.txt and base_tokens.txt do not hold the same atoms")
    return bad


def main():
    base, allowed = load()
    print("%d atoms of the base (%d active without open), %d allowed atoms (%d of them not in the base)"
          % (len(base), sum(1 for s in base.values() if s == "global"), len(allowed), len(allowed - set(base))))
    for name, items in classes(base, allowed).items():
        print("%s: %d" % (name, len(items)))
        print("   " + " ".join(items))
    bad = facts(base, allowed)
    for b in bad:
        print("FACT DOES NOT HOLD: " + b)
    print("facts F1 to F5: %s" % ("hold" if not bad else "%d problems" % len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
