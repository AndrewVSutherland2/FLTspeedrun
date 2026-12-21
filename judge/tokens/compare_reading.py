#!/usr/bin/env python3
"""
compare_reading.py SRC OUT [--json FILE]
    compares Lean's own reading of the .lean files below SRC (the output OUT of
    lean_reading.sh, which runs LeanReading.lean) with the reading of judge/flttokens.py, and
    reports every place where the two disagree about what is a comment, what is a string or
    character literal (or a piece of an interpolated string), what is a quoted name, and where
    Lean reads code that the lexer does not read as code.  Exit status 0 if they agree
    everywhere, 1 if not.  For the organizers; not used by the judge and not run in CI.

Lean's reading: every atom, identifier and literal of the parsed syntax with its position, and
the text that Lean skipped between tokens (white space and comments only), from which the
comments are read off.  Positions that Lean did not reach (after a parse error) are not
compared; files with errors are listed.  The lexer's reading: its tokens and comments.
Disagreements inside a frozen file (byte for byte as in record 8) are listed apart: such a file
cannot change, and the rules that keep the two readings together do not apply inside it.

It also compares where words begin: every identifier that Lean reads where the lexer begins a
token must begin where the word rules look at one (flttokens.word_places: the start of a name or
dot word of the lexer, or the place after a field index inside one) and end where they say, and
every atom of the base that Lean reads there and that contains a letter or begins with a number
sign must begin at such a place (an atom such as eval% or Type*) or be the symbol of the lexer
(the atoms that a notation command declares, such as capital sigma K, are rule notation's).  Words
that Lean reads strictly inside a token of the lexer (after an atom of the lexer's table that is
not in scope, such as R[X] read as [, X, ]) are reported apart: rule reading looks at them.
"""
import argparse, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import flttokens as ft

UNKNOWN, SPACE, CODE, STRING, NAMELIT, COMMENT = 0, 1, 2, 3, 4, 5
NAMES = {SPACE: "white space", CODE: "code", STRING: "string", NAMELIT: "quoted name", COMMENT: "comment",
         UNKNOWN: "not read"}


def char_offsets(text):
    """byte offset -> character offset, for the byte offsets that begin a character (and the end)."""
    m = {}; b = 0
    for i, ch in enumerate(text):
        m[b] = i
        b += len(ch.encode("utf-8"))
    m[b] = len(text)
    return m


def mark_gap(text, cls, a, b, problems):
    """Text that Lean skipped: white space and comments."""
    i = a
    while i < b:
        c = text[i]
        if c in ft.SPACE:
            cls[i] = SPACE; i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i, b)
            j = b if j < 0 else j
            for k in range(i, j):
                cls[k] = COMMENT
            i = j
        elif text.startswith("/-", i):
            j = i + 3; depth = 1
            while depth and j < b:
                m = ft.RE_COMMENT_MARK.search(text, j, b)
                if m is None:
                    j = b; break
                depth += 1 if m.group() == "/-" else -1
                j = m.end()
            for k in range(i, min(j, b)):
                cls[k] = COMMENT
            i = j
        else:
            problems.append("Lean skipped %r at offset %d, which is neither white space nor a comment" % (c, i))
            i += 1


def word_like(a):
    return a.startswith("#") or any(c.isalpha() for c in a)


def compare_words(text, ljson, R):
    """[(offset, what, word)]: where Lean begins a word that the word rules do not see as one,
    and [(offset, word)]: word-like atoms that Lean reads inside a token of the lexer."""
    off = char_offsets(text)
    places, symbols = ft.word_places(text, R)
    starts = set(t[1] for t in ft.Lexer(text, R).tokens())
    bad, inside = [], []
    for line in open(ljson, encoding="utf-8"):
        x = json.loads(line)
        if x[0] not in ("A", "I"):
            continue
        a, b = off[x[1]], off[x[2]]
        s = text[a:b]
        if a >= b:              # syntax that a macro made, with the position of the text it replaces
            continue
        if a not in places and a not in starts:
            if x[0] == "I" or word_like(s):
                inside.append((a, s))           # strictly inside a token of the lexer: rule reading
        elif x[0] == "I":
            if a not in places:
                bad.append((a, "an identifier where the word rules see none", s))
            elif places[a] != b:
                bad.append((a, "an identifier that ends elsewhere than the word rules say", s))
        elif word_like(s) and a not in places and symbols.get(a) != s and s in R.base_words:
            bad.append((a, "a word-like atom where the lexer has another token", s))
    return bad, inside


def lean_classes(text, ljson, problems):
    n = len(text); cls = bytearray(n); errors = None
    off = char_offsets(text)
    gaps, spans = [], []
    for line in open(ljson, encoding="utf-8"):
        x = json.loads(line)
        if x[0] == "E":
            errors = x[1]; continue
        if x[0] == "L":
            kind, a, b = x[1], off[x[2]], off[x[3]]
            c = STRING if kind in ("str", "char", "interpolated") else NAMELIT if kind == "name" else CODE
        elif x[0] in ("A", "I"):
            a, b, c = off[x[1]], off[x[2]], CODE
        elif x[0] == "D":
            a, b, c = off[x[1]], off[x[2]], COMMENT
        elif x[0] == "G":
            gaps.append((off[x[1]], off[x[2]])); continue
        else:
            continue
        spans.append((a, b, c))
    # white space and comments first; then doc comments (the white space after their opening
    # token is part of them); then tokens and literals
    for a, b in gaps:
        mark_gap(text, cls, a, b, problems)
    for a, b, c in sorted(spans, key=lambda s: (s[2] != COMMENT, s[2] == CODE)):
        for k in range(a, b):
            cls[k] = c
    return cls, errors


def lexer_classes(text, R):
    n = len(text); cls = bytearray([SPACE]) * n
    lx = ft.Lexer(text, R)
    lx.comment_spans = []
    for t in lx.tokens():
        c = {"string": STRING, "char": STRING, "namelit": NAMELIT}.get(t[0], CODE)
        for k in range(t[1], t[2]):
            cls[k] = c
    for a, b in lx.comment_spans:
        for k in range(a, b):
            cls[k] = COMMENT
    return cls


def compare(text, lean, lexer):
    """[(start, end, lean class, lexer class)]: maximal runs where the readings disagree."""
    out = []; start = None
    def bad(k):
        a, b = lean[k], lexer[k]
        if a == UNKNOWN:
            return False
        if (a == COMMENT) != (b == COMMENT) or (a == STRING) != (b == STRING) or (a == NAMELIT) != (b == NAMELIT):
            return True
        return a == CODE and b != CODE
    for k in range(len(text) + 1):
        if k < len(text) and bad(k):
            if start is None:
                start = k
        elif start is not None:
            out.append((start, k, lean[start], lexer[start])); start = None
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("src"); ap.add_argument("out"); ap.add_argument("--json")
    a = ap.parse_args()
    R = ft.rules()
    files = [l.strip() for l in open(os.path.join(a.out, "files.txt")) if l.strip()]
    report = {"files": len(files), "compared_chars": 0, "disagreements": [], "frozen_disagreements": [],
              "lean_errors": {}, "problems": [], "word_disagreements": [], "words_inside": {}, "lean_words": 0}
    for rel in files:
        mod = rel[:-5].replace("/", ".")
        text = open(os.path.join(a.src, rel), encoding="utf-8").read()
        ljson = os.path.join(a.out, mod + ".ljson")
        if not os.path.exists(ljson):
            report["problems"].append("%s: Lean wrote nothing" % rel); continue
        problems = []
        lean, errors = lean_classes(text, ljson, problems)
        report["problems"] += ["%s: %s" % (rel, p) for p in problems]
        if errors:
            report["lean_errors"][rel] = errors
        lexer = lexer_classes(text, R)
        report["compared_chars"] += sum(1 for c in lean if c != UNKNOWN)
        frozen = R.frozen.get(rel) == ft.git_blob_id(text.encode("utf-8"))
        if not frozen:
            bad, inside = compare_words(text, ljson, R)
            for at, what, word in bad:
                report["word_disagreements"].append({"file": rel, "line": text.count("\n", 0, at) + 1, "what": what,
                                                     "text": word[:80]})
            for _, word in inside:
                report["words_inside"][word] = report["words_inside"].get(word, 0) + 1
        for s, e, lc, xc in compare(text, lean, lexer):
            line = text.count("\n", 0, s) + 1
            report["frozen_disagreements" if frozen else "disagreements"].append(
                {"file": rel, "line": line, "start": s, "end": e, "lean": NAMES[lc], "lexer": NAMES[xc],
                 "text": text[s:e][:80]})
    for d in report["disagreements"][:200]:
        print("%s:%d: Lean reads %s, the lexer %s: %s" % (d["file"], d["line"], d["lean"], d["lexer"], ascii(d["text"])))
    for p in report["problems"][:50]:
        print("problem: " + p)
    for f, n in sorted(report["lean_errors"].items()):
        print("Lean reported %d error(s) in %s (compared up to where it read)" % (n, f))
    if report["frozen_disagreements"]:
        print("in the frozen files (byte for byte as in record 8, so fixed): %d disagreement(s), first ones:"
              % len(report["frozen_disagreements"]))
        for d in report["frozen_disagreements"][:5]:
            print("  %s:%d: Lean reads %s, the lexer %s: %s" % (d["file"], d["line"], d["lean"], d["lexer"], ascii(d["text"])))
    for d in report["word_disagreements"][:100]:
        print("%s:%d: Lean reads %s: %s" % (d["file"], d["line"], d["what"], ascii(d["text"])))
    if report["words_inside"]:
        print("identifiers and word-like atoms that Lean reads inside a token of the lexer (rule reading looks at "
              "them): %s" % ", ".join("%s %d" % (ascii(w), n) for w, n in sorted(report["words_inside"].items())))
    print("compare_reading: %d files, %d characters compared, %d disagreement(s) outside the frozen files, "
          "%d word(s) that the word rules do not see where Lean reads them"
          % (report["files"], report["compared_chars"], len(report["disagreements"]), len(report["word_disagreements"])))
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=1, ensure_ascii=True)
    return 1 if report["disagreements"] or report["problems"] or report["word_disagreements"] else 0


if __name__ == "__main__":
    sys.exit(main())
