"""The source rules of the leaderboard "lines" that need no Lean: judge/check_source.py applies them in the
build job and in the record run, judge/lines/measure.py in the judge job before it runs the counter.

A directory is refused if one of its Lean files
  lexical   is not valid UTF-8, or has an unterminated comment, string or quoted name;
  command   contains a command that defines syntax, that runs code while the proof is built, or that
            begins with #: a word of forbidden_words.txt, anywhere in the code (comments and strings
            do not count), as a word of its own (not as part of a dotted name such as List.prefix).

The project file of the base turns on Lean's option meta.restrict, which refuses such commands during the build.
These rules do not rely on it: they are checked without Lean, and before anything of a submission runs.

This is the place for the rules of the board.  A rule that needs Lean's own reading of the file (the
kind of each command, the attributes, the options) belongs in the counter, which reports violations of
the same form (measure.py).

The files are read with the lexer of judge/flttokens.py.  Standard library only.
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import flttokens as ft

MAX_LISTED = 500                # violations listed in full; all are counted
RE_HASH_WORD = re.compile(r"#[A-Za-z_][A-Za-z0-9_'!?]*")


def forbidden_words(path=os.path.join(HERE, "forbidden_words.txt")):
    """{word: reason}: a tab-separated file; lines that begin with '# ' and blank lines are comments."""
    out = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if line.strip() and not line.startswith("# "):
                word, reason = line.split("\t")
                if word in out or not reason:
                    raise ValueError("forbidden_words.txt: bad line for %r" % word)
                out[word] = reason
    return out


def check(files, words=None):
    """The rules on all files, a list of (path, bytes).  Returns {"ok", "violations": [{"rule", "file",
    "line", "word", "message"}], "counts": {rule: number}}, like flttokens.cmd_check."""
    words = forbidden_words() if words is None else words
    listed = []; counts = {}

    def record(rule, path, line, word, message):
        counts[rule] = counts.get(rule, 0) + 1
        if len(listed) < MAX_LISTED:
            listed.append({"rule": rule, "file": path, "line": line, "word": word, "message": message})

    for path, data in files:
        text, ok = ft.decode(data)
        if not ok:
            record("lexical", path, 0, "", "not valid UTF-8")
        lexer = ft.Lexer(text)
        at, line = 0, 1                           # the line of the token looked at last
        for kind, start, end, _, comps in lexer.tokens():
            word = None
            if text[start] == "#":                # one symbol of the lexer, or # and then a name
                m = RE_HASH_WORD.match(text, start)
                word = m.group() if m else None
            elif kind == "word" and len(comps) == 1:
                word = comps[0]
            if word in words:
                line += text.count("\n", at, start); at = start
                record("command", path, line, word, words[word])
        for offset, message in lexer.errors:
            record("lexical", path, text.count("\n", 0, offset) + 1, "", message)
        if lexer.error_count > len(lexer.errors):
            counts["lexical"] += lexer.error_count - len(lexer.errors)
    return {"ok": not counts, "violations": listed, "counts": counts}
