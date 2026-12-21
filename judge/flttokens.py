#!/usr/bin/env python3
r"""
flttokens.py -- the score and the source rules of the leaderboard "tokens", computed from the
text of the Lean files alone.

  flttokens.py count  SOURCE [--json OUT]    the score: tokens of every .lean file of SOURCE
  flttokens.py check  SOURCE [--json OUT]    the source rules; every violation with file, line, word
  flttokens.py tokens FILE                   the tokens of one file, one per line (for inspection)
  flttokens.py words  SOURCE --list FILE     which words of FILE occur as tokens, and how often

  SOURCE is  --dir DIR  (the .lean files below DIR, without following symbolic links and
  without .lake/) or  --repo GITDIR --rev REV [--path DIR]  (the .lean blobs below DIR in commit
  REV, read with git plumbing, without a checkout; DIR defaults to proof-tokens).

Nothing from SOURCE is executed or imported.  The text is read in time linear in its length
and with memory bounded by its size (not by the number of violations).  Exit status: 0 success
(count) or no violation (check); 1 violations; 2 the files themselves exceed a limit of this
tool or are not regular files (a refusal of the submission); 3 this tool could not do its work
(git failed, bad arguments, an internal error), which says nothing about the submission.
Standard library only; the rule data are the text files in judge/tokens/.

THE LEXER.  A fixed reading of Lean 4 source that does not use Lean's parser, so that nothing a
submission declares can change how its text is counted.  It reads the text from the start; at
each position the first of these rules that applies gives the next token:

  1. Spaces, tabs, carriage returns and line feeds separate tokens and count nothing.
  2. "--" starts a comment up to the end of the line.  "/-" starts a block comment, which nests
     and ends at the matching "-/"; as in Lean, the character after "/-" is skipped before the
     search begins.  Doc comments "/--" and module comments "/-!" are block comments.  Comments
     count nothing.
  3. A string literal: '"' up to the next '"' that is not escaped; a backslash escapes the next
     character (this covers \", \\, \n, \x.., \u.... and string gaps).  If the token before it
     is a word ending in "!" (s!, m!, f!, ...) or one of throwError, throwErrorAt, dbg_trace, the
     string is interpolated: each "{" opens a term, which is read by these same rules up to the
     matching "}", and each piece of the string from a quote or brace to the next brace or quote
     is a string token of its own.
  4. A character literal: "'" not followed by "'", then one character or one escape (\x and two
     characters, \u and four, \ and one), then "'".  Otherwise the "'" is a symbol by rule 10
     and the file has a lexical error.
  5. A numeric literal, starting with a decimal digit: 0b, 0o or 0x followed by digits of that
     base and underscores; or decimal digits and underscores, then (unless ".." follows) an
     optional fractional part ("." and digits, or a bare ".") and an optional exponent ("e" or
     "E", an optional sign, digits).
  6. A quoted name: a backquote followed by a name (rule 8, without numeric components).
  7. A raw string: "r", any number of "#", '"', up to the first '"' followed by as many "#".
  8. A name: an identifier component, then any number of "." each followed by another component.
     A component is either a name start followed by name characters, or any text between
     guillemets (U+00AB, U+00BB), or (not as the first component) a run of decimal digits.  Name
     start: an ASCII letter, "_", or a letter-like character; name character: also an ASCII
     digit, "'", "!", "?" or a subscript (exactly Lean 4.34.1's isIdFirst and isIdRest).
  9. A dot name: "." directly followed by a name as in rule 8 (".inl", "(f x).le", "x.1").
 10. A symbol: the longest multi-character symbol of the table that starts here, otherwise a
     single character.  The table is every token of the frozen base's token table (all scoped
     notation activated) of two or more characters whose first character starts neither a name,
     a number, a string, nor a guillemet name (judge/tokens/base_tokens.txt).

Where it differs from Lean on accepted input, deliberately: a name with numeric components
(h.1.2) and a dot name (.inl, (f x).le) are one token, where Lean reads separate dots, names
and field indices; tokens of Lean's table that begin with a name character (Type*, R>=0 written
with the Unicode sign) are not used, so they read as a name and symbols; symbols are taken from
one global table, while Lean's table depends on what a file imports and opens; any word ending
in "!" before a string makes it interpolated.  On input that Lean refuses (tabs, carriage
returns, invalid escapes, malformed literals) the lexer still gives a definite reading.

THE SCORE is the sum over all tokens: a string literal (or piece of an interpolated string) or a
numeric literal counts ceil(n / 4) tokens, where n is its length in characters as written,
delimiters included; every other token counts 1.  Comments count nothing.

THE RULES (check), on every .lean file, with the data in judge/tokens/:
  lexical      the file is valid UTF-8 and lexes without error (no unterminated comment, string,
               raw string, quoted name or interpolated string, no malformed character literal)
  tactic       no token is a tactic keyword of the base (base_tactics.txt) that is not on the
               allowed list (allowed_tactics.txt); a dot word counts as its name (".simp" is the
               focusing dot and the tactic simp), and so does the first component of a name
               whose second component is a number (Lean reads h.1 as h and the field 1)
  metaprogram  no token is a word of banned_words.txt (the backquote also as the start of a
               quoted name), and no name, other than a module name directly after "import" or
               "import all", equals an entry of banned_names.txt or begins with one followed by
               a dot (after dropping a leading _root_); not applied inside a frozen file
  frozen       a file at a path of frozen_files.txt has exactly the git blob id given there
  option       "set_option" is followed by an option of options.txt and a permitted value
  restricted   a word of restricted_words.txt occurs as a token (a name of one component, after
               dropping a leading _root_ and guillemets, or a dot word that is not a field after
               a name or a closing bracket) at most as many times in all the files together,
               frozen files included, as the file says: as often as in record 8 (0 for a word
               that record 8 does not use, which is thus banned).  These are 39 of the 44 tactic
               keywords that are allowed only because record 0 has them as tokens, never as
               tactics; most are ordinary names too (hint, bound, field, group, ...), so they
               cannot be banned outright.  The other five (_, fun, if, open, set_option) are
               keywords of terms and commands and have no limit.  The violation names the file
               and line of the first occurrence beyond the limit, in the order of the paths.
The following four rules make sure that Lean and this lexer agree on what is a comment, a
string and code, whatever notation is in scope; they do not apply inside a frozen file.
  layout       a comment, and a string literal, begins at the start of the file or directly
               after white space; "--" and "/-" occur in code only where a comment begins; a doc
               comment (/-- or /-!) does not begin with a comment (Lean skips white space and
               comments after the opening token, so it would end elsewhere)
  literal      no raw string literal, no character literal, and no single quote that Lean could
               take for the start of one (followed by a backslash, or by one character other
               than a single quote and then a single quote); no string literal contains a brace
               (so that no string is interpolated: the words that interpolate, s! m! f! and the
               others, are banned words as well)
  notation     a notation command (notation, infix, infixl, infixr, prefix, postfix) has only
               names, numerals, string literals and the symbols : ( ) := + - , before its "=>",
               and each string literal is a plain atom of allowed_atoms.txt, the atoms that the
               notation commands of record 8 declare
  reading      with any of the atoms of the base (base_tokens.txt, every scoped notation) and of
               allowed_atoms.txt in Lean's token table, Lean never begins a token that a rule
               looks at (a banned or restricted word, a banned name, set_option, a notation
               command, a banned symbol) where the lexer does not begin the same token (for
               instance after an atom that ends with a letter, as in the base's "->r" followed
               directly by a word); the check follows every way in which Lean's tokenizer can
               split the text
"""
import argparse, hashlib, json, os, re, stat, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "tokens")

MAX_FILES = 5000
MAX_FILE_BYTES = 4 << 20
MAX_TOTAL_BYTES = 64 << 20
MAX_LISTED = 500                # violations listed in full; all are counted
MAX_ERRORS = 50                 # lexical errors kept per file; all are counted
MAX_INTERPOLATION_DEPTH = 32

# ----------------------------------------------------------------------------- characters
# Lean 4.34.1, Init/Meta/Defs.lean: isLetterLike, isSubScriptAlnum, isIdFirst, isIdRest.
LETTER_LIKE = ("\u03b1-\u03ba\u03bc-\u03c9"             # Greek small letters except lambda
               "\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9"   # Greek capitals except Pi and Sigma
               "\u03ca-\u03fb"                          # Coptic and more Greek
               "\u1f00-\u1ffe"                          # Greek extended
               "\u2100-\u214f"                          # letterlike symbols
               "\U0001d49c-\U0001d59f"                  # script, double-struck, Fraktur letters
               "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff"   # Latin-1 letters, not times or divide
               "\u0100-\u017f")                         # Latin Extended-A
SUBSCRIPTS = "\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
RE_ID_FIRST = re.compile("[A-Za-z_%s]" % LETTER_LIKE)
RE_ID_REST = re.compile("[A-Za-z0-9_'!?%s%s]*" % (LETTER_LIKE, SUBSCRIPTS))
RE_WS = re.compile("[ \t\r\n]+")
RE_DIGITS = re.compile("[0-9]+")
RE_DEC = re.compile("[0-9][0-9_]*")
RE_BASE = {"b": re.compile("[01_]*"), "o": re.compile("[0-7_]*"), "x": re.compile("[0-9a-fA-F_]*")}
RE_COMMENT_MARK = re.compile("-/|/-")
RE_STRING_END = re.compile(r'[\\"]')
RE_INTERP_END = re.compile(r'[\\"{]')
DIGITS = "0123456789"
OPEN_Q = "\u00ab"                # guillemets around a quoted name component
CLOSE_Q = "\u00bb"
BACKQUOTE = "\u0060"
INTERPOLATING_WORDS = frozenset(["throwError", "throwErrorAt", "dbg_trace"])
SPACE = " \t\r\n"
# The commands that declare notation atoms (all of them are among the 40 permitted commands).
NOTATION_WORDS = frozenset(["notation", "infix", "infixl", "infixr", "prefix", "postfix"])
# Words that no rule bans but that the rules read, so that Lean must never read one of them
# where the lexer reads none (rule reading).
SPECIAL_WORDS = NOTATION_WORDS | frozenset(["set_option", "import"])
# What may stand between a notation command and its "=>", besides string literals (the atoms)
# and names (variables, precedences, priorities): ":42", ":max", "(name := x)", "(priority := high)".
NOTATION_SYMBOLS = frozenset([":", "(", ")", ":=", "+", "-", ","])
MAX_NOTATION_TOKENS = 100
# A dot directly after one of these characters (or a name character) is a projection, as in
# (f x).le or h.1.mono: Lean reads the name after it as a field, never as a keyword.  After any
# other character, or after white space, a dot followed by a name can be Lean's focusing dot
# followed by a tactic (".simp" is "· simp").
CLOSERS = ")]}" + chr(0x27e9) + chr(0xbb)
# Marks of the positions of a text, for rule reading: where the lexer begins a name, a symbol or
# another token of code, and the positions inside such a token.
NAME_START, SYM_START, OTHER_START, INSIDE = 1, 2, 3, 4


def is_id_first(c):
    return RE_ID_FIRST.match(c) is not None


def is_word(s):
    """A single name component as Lean reads it: a name start, then name characters."""
    return bool(s) and is_id_first(s[0]) and RE_ID_REST.match(s, 1).end() == len(s)


# ----------------------------------------------------------------------------- rule data
def read_list(name, columns=1):
    """The lines of a data file of judge/tokens/: lines starting with '# ' and blank lines are
    skipped; fields are separated by tabs.  The first 'columns' fields of each line."""
    out = []
    with open(os.path.join(DATA, name), encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line.strip() or line.startswith("# "):
                continue
            fields = line.split("\t")
            if len(fields) < columns:
                raise ValueError("%s: a line has fewer than %d fields" % (name, columns))
            out.append(fields[:columns] if columns > 1 else fields[0])
    return out


class Rules:
    def __init__(self, allowed_atoms=None):
        """allowed_atoms: the atoms that notation commands may declare, instead of those of
        allowed_atoms.txt (make_atoms.py, which writes that file, passes an empty set)."""
        tokens = read_list("base_tokens.txt")
        self.symbols = set(t for t in tokens if len(t) >= 2 and not is_id_first(t[0])
                           and t[0] not in DIGITS + '"' + OPEN_Q)
        lengths = {}
        for t in self.symbols:
            lengths.setdefault(t[0], set()).add(len(t))
        self.sym_lengths = {c: sorted(ls, reverse=True) for c, ls in lengths.items()}
        self.base_tactics = frozenset(read_list("base_tactics.txt"))
        self.keywords = frozenset(t for t in tokens if is_word(t)) | self.base_tactics
        self.allowed_tactics = frozenset(read_list("allowed_tactics.txt"))
        self.banned_tactics = self.base_tactics - self.allowed_tactics
        self.banned_words = frozenset(read_list("banned_words.txt"))
        self.banned_names = [tuple(p.split(".")) for p in read_list("banned_names.txt")]
        self.frozen = dict(read_list("frozen_files.txt", 2))
        self.options = {name: (kind, lo, hi) for name, kind, lo, hi in read_list("options.txt", 4)}
        self.restricted = {}
        for word, limit in read_list("restricted_words.txt", 2):
            if not is_word(word) or not limit.isdigit() or word in self.restricted:
                raise ValueError("restricted_words.txt: bad line for %r" % word)
            self.restricted[word] = int(limit)
        # Every atom that Lean's token table can hold in a file of a submission: the whole table
        # of the base (every scoped notation activated) and the atoms of allowed_atoms.txt, the
        # only ones that a notation command of a submission may declare.  (The frozen files add
        # none: Lean's table with all of record 8 imported is the base's.)
        self.allowed_atoms = frozenset(read_list("allowed_atoms.txt") if allowed_atoms is None else allowed_atoms)
        for a in self.allowed_atoms:
            if not a or any(c in SPACE or c in '"\'' + BACKQUOTE + OPEN_Q + CLOSE_Q for c in a) or "--" in a or "/-" in a:
                raise ValueError("allowed_atoms.txt: an atom that the rules cannot admit: %r" % a)
        self.atoms = frozenset(tokens) | self.allowed_atoms
        by_first, type2 = {}, {}
        for a in self.atoms:
            by_first.setdefault(a[0], set()).add(len(a))
            if is_id_first(a[0]) and not is_word(a):
                type2.setdefault(a[0], set()).add(len(a))
        # atoms that begin like a name but are not names (Type*, T(, the nonnegative reals)
        self.type2_atoms = frozenset(a for a in self.atoms if is_id_first(a[0]) and not is_word(a))
        self.atom_lengths = {c: sorted(ls, reverse=True) for c, ls in by_first.items()}
        self.type2_lengths = {c: sorted(ls, reverse=True) for c, ls in type2.items()}
        self.interesting_words = (self.banned_tactics | self.banned_words | frozenset(self.restricted)
                                  | SPECIAL_WORDS)
        self.interesting_atoms = frozenset(a for a in self.atoms if a in self.interesting_words)


_RULES = []


def rules():
    if not _RULES:
        _RULES.append(Rules())
    return _RULES[0]


# ----------------------------------------------------------------------------- the lexer
# A token is a tuple (kind, start, end, charge, components):
#   kind        "word" (rule 8), "dotword" (rule 9), "namelit" (rule 6), "symbol" (rule 10),
#               "string" (rules 3 and 7; one piece of an interpolated string), "number" (rule 5),
#               "char" (rule 4)
#   start, end  character offsets in the text
#   charge      what it counts: 1, or ceil(length / 4) for strings and numbers
#   components  for words, dot words and quoted names: the name components, guillemets removed
def charge(length):
    return max(1, (length + 3) // 4)


class Lexer:
    """The tokens of one text, produced in order by tokens(); lexical errors are collected in
    errors (at most MAX_ERRORS of them, all of them counted in error_count)."""

    def __init__(self, text, R=None):
        self.text = text
        self.R = R or rules()
        self.errors = []
        self.error_count = 0
        self.last_close = text.rfind(CLOSE_Q)
        self.on_comment = None          # called with the offset of every comment (rule layout)
        self.comment_spans = None       # if a list: (start, end) of every comment is appended

    def error(self, offset, msg):
        self.error_count += 1
        if len(self.errors) < MAX_ERRORS:
            self.errors.append((offset, msg))

    def name(self, j, numeric):
        """(end, components) of the name at j, or (None, None) after an unterminated quote."""
        text = self.text; n = len(text); comps = []
        while True:
            c = text[j]
            if c == OPEN_Q:
                e = text.find(CLOSE_Q, j + 1) if j < self.last_close else -1
                if e < 0:
                    self.error(j, "unterminated quoted name")
                    return None, None
                comps.append(text[j + 1:e]); j = e + 1
            elif c in DIGITS:
                e = RE_DIGITS.match(text, j).end()
                comps.append(text[j:e]); j = e
            else:
                e = RE_ID_REST.match(text, j + 1).end()
                comps.append(text[j:e]); j = e
            if j + 1 < n and text[j] == ".":
                d = text[j + 1]
                if d == OPEN_Q or is_id_first(d) or (numeric and d in DIGITS):
                    j += 1
                    continue
            return j, comps

    def tokens(self):
        text = self.text; R = self.R; n = len(text); i = 0
        interp = []                 # brace depth of each open interpolated string
        prev = None
        while i < n:
            c = text[i]
            if c in " \t\r\n":
                i = RE_WS.match(text, i).end()
                continue
            if c == "-" and text.startswith("-", i + 1):
                if self.on_comment:
                    self.on_comment(i)
                j = text.find("\n", i)
                if self.comment_spans is not None:
                    self.comment_spans.append((i, n if j < 0 else j))
                i = n if j < 0 else j
                continue
            if c == "/" and text.startswith("-", i + 1):
                if self.on_comment:
                    self.on_comment(i)
                j = i + 3; depth = 1
                while depth:
                    m = RE_COMMENT_MARK.search(text, j) if j < n else None
                    if m is None:
                        self.error(i, "unterminated comment")
                        j = n
                        break
                    depth += 1 if m.group() == "/-" else -1
                    j = m.end()
                if self.comment_spans is not None:
                    self.comment_spans.append((i, j))
                i = j
                continue
            if interp and c == "}" and interp[-1] == 0:
                interp.pop()
                tok = self.string(i, i + 1, True, interp)
            elif c == '"':
                interpolated = (prev is not None and prev[0] == "word" and len(prev[4]) == 1
                                and (prev[4][0].endswith("!") or prev[4][0] in INTERPOLATING_WORDS))
                tok = self.string(i, i + 1, interpolated, interp)
            elif c == "'" and text[i + 1:i + 2] != "'":
                j = i + 1
                if text[j:j + 1] == "\\":
                    k = text[j + 1:j + 2]
                    j += 4 if k == "x" else 6 if k == "u" else 2
                else:
                    j += 1
                if text[j:j + 1] == "'":
                    tok = ("char", i, j + 1, 1, None)
                else:
                    self.error(i, "malformed character literal")
                    tok = ("symbol", i, i + 1, 1, None)
            elif c in DIGITS:
                tok = self.number(i)
            elif c == BACKQUOTE and i + 1 < n and (text[i + 1] == OPEN_Q or is_id_first(text[i + 1])):
                j, comps = self.name(i + 1, False)
                tok = ("namelit", i, j, 1, comps) if j else ("symbol", i, i + 1, 1, None)
            elif c == "r" and text[i + 1:i + 2] in ('"', "#") and self.raw_start(i):
                tok = self.raw(i)
            elif c == OPEN_Q or is_id_first(c):
                j, comps = self.name(i, True)
                tok = ("word", i, j, 1, comps) if j else ("symbol", i, i + 1, 1, None)
            elif c == "." and i + 1 < n and (text[i + 1] == OPEN_Q or is_id_first(text[i + 1]) or text[i + 1] in DIGITS):
                j, comps = self.name(i + 1, True)
                tok = ("dotword", i, j, 1, comps) if j else ("symbol", i, i + 1, 1, None)
            else:
                j = i + 1
                if interp and c in "{}":
                    interp[-1] += 1 if c == "{" else -1
                else:
                    for L in R.sym_lengths.get(c, ()):
                        s = text[i:i + L]
                        if len(s) == L and s in R.symbols and not (interp and ("{" in s or "}" in s)):
                            j = i + L
                            break
                tok = ("symbol", i, j, 1, None)
            yield tok
            prev = tok
            i = tok[2]
        if interp:
            self.error(n, "unterminated interpolated string")

    def string(self, start, i, interpolated, interp):
        """A string literal, or a piece of an interpolated one, from start (its opening quote
        or the closing brace of a term); i is the first character of its body."""
        text = self.text; n = len(text)
        pat = RE_INTERP_END if interpolated else RE_STRING_END
        while True:
            m = pat.search(text, i)
            if m is None:
                self.error(start, "unterminated string literal")
                return ("string", start, n, charge(n - start), None)
            ch = m.group()
            if ch == "\\":
                i = m.end() + 1
                continue
            if ch == "{":
                if len(interp) >= MAX_INTERPOLATION_DEPTH:
                    self.error(m.start(), "interpolated strings nested too deeply")
                    i = m.end()
                    continue
                interp.append(0)
            return ("string", start, m.end(), charge(m.end() - start), None)

    def raw_start(self, i):
        j = i + 1
        while j < len(self.text) and self.text[j] == "#":
            j += 1
        return self.text[j:j + 1] == '"'

    def raw(self, i):
        text = self.text
        h = i + 1
        while text[h] == "#":
            h += 1
        close = '"' + "#" * (h - i - 1)
        e = text.find(close, h + 1)
        if e < 0:
            self.error(i, "unterminated raw string")
            e = len(text)
        else:
            e += len(close)
        return ("string", i, e, charge(e - i), None)

    def number(self, i):
        j = number_end(self.text, i)
        if j == i + 2 and self.text[i] == "0" and self.text[i + 1].lower() in "box":
            self.error(i, "numeric literal without digits")
        return ("number", i, j, charge(j - i), None)


def number_end(text, i):
    """The end of the numeric literal that starts with the digit at i (rule 5 of the lexer)."""
    n = len(text)
    nxt = text[i + 1:i + 2].lower()
    if text[i] == "0" and nxt and nxt in "box":
        return RE_BASE[nxt].match(text, i + 2).end()
    j = RE_DEC.match(text, i).end()
    if not text.startswith("..", j):
        if j < n and text[j] == ".":
            j = RE_DIGITS.match(text, j + 1).end() if text[j + 1:j + 2] in tuple(DIGITS) else j + 1
        if j < n and text[j] in "eE":
            k = j + 1
            if text[k:k + 1] in ("+", "-"):
                k += 1
            if text[k:k + 1] in tuple(DIGITS):
                j = RE_DIGITS.match(text, k).end()
    return j


def lex(text, R=None):
    """All tokens and the lexical errors of a text (for tests and small inputs)."""
    lx = Lexer(text, R)
    toks = list(lx.tokens())
    return toks, lx.errors


# ----------------------------------------------------------------------------- the score
KINDS = ("keyword", "name", "symbol", "string", "number", "char")


def kind_of(tok, R):
    k = tok[0]
    if k == "word":
        return "keyword" if len(tok[4]) == 1 and tok[4][0] in R.keywords else "name"
    if k in ("dotword", "namelit"):
        return "name"
    return k


def count_text(text, R=None):
    """(score, charges by kind, number of lexical errors, first errors) of one text."""
    R = R or rules()
    lx = Lexer(text, R)
    kinds = dict.fromkeys(KINDS, 0)
    for t in lx.tokens():
        kinds[kind_of(t, R)] += t[3]
    return sum(kinds.values()), kinds, lx.error_count, lx.errors


# ----------------------------------------------------------------------------- the rules
def strip_root(comps):
    while len(comps) > 1 and comps[0] == "_root_":
        comps = comps[1:]
    return comps


def banned_name(comps, R):
    comps = tuple(strip_root(list(comps)))
    for p in R.banned_names:
        if comps[:len(p)] == p:
            return ".".join(p)
    return None


def is_projection(text, dot):
    """Is the dot at offset dot directly after a name character or a closing bracket?"""
    if dot == 0:
        return False
    c = text[dot - 1]
    return c in CLOSERS or RE_ID_REST.match(c).end() == 1


def lean_single(comps):
    """Does Lean read a name of the lexer with these components as one identifier of a single
    component (h of h.1.2, where .1 and .2 are field indices for Lean)?"""
    return len(comps) == 1 or comps[1].isdigit()


def interesting(comps, R):
    """Does some rule look at a name with these components, as Lean would read it?"""
    comps = strip_root(list(comps))
    return (len(comps) == 1 and comps[0] in R.interesting_words) or banned_name(comps, R) is not None


RE_LEAN_COMPONENT = re.compile("[A-Za-z_%s][A-Za-z0-9_'!?%s%s]*|%s[^%s]*%s" % (
    LETTER_LIKE, LETTER_LIKE, SUBSCRIPTS, OPEN_Q, CLOSE_Q, CLOSE_Q))
RE_LEAN_NAME = re.compile("(?:%s)(?:\\.(?:%s))*" % (RE_LEAN_COMPONENT.pattern, RE_LEAN_COMPONENT.pattern))


def lean_components(s):
    return [c[1:-1] if c.startswith(OPEN_Q) else c for c in RE_LEAN_COMPONENT.findall(s)]


def lexer_symbol(text, q, R):
    """The symbol that the lexer reads at q (outside interpolated strings)."""
    for L in R.sym_lengths.get(text[q], ()):
        s = text[q:q + L]
        if len(s) == L and s in R.symbols:
            return s
    return text[q]


def reading_problems(text, starts, marks, R):
    """[(offset, word)]: the places where Lean, with some of the atoms of R.atoms in its token
    table, can begin a token that a rule looks at (a banned or restricted word, a banned name,
    set_option, a notation command, a banned symbol) where the lexer begins no such token.

    starts: the offsets where the lexer begins a token of code; marks: per offset NAME_START,
    SYM_START, OTHER_START, INSIDE (strictly inside a token of code) or 0.  Lean is assumed to
    be able to begin a token wherever the lexer does; from there every way in which Lean's
    tokenizer can continue is followed (an identifier as long as possible, or any atom of
    R.atoms that matches, if it is at least as long; a numeral, or only its digits as a field
    index), and every position strictly inside a token of the lexer that is reached is explored
    in the same way.  The work is linear in the length of the text."""
    n = len(text); out = []; todo = []; seen = set()
    atoms, type2_atoms, interesting_atoms = R.atoms, R.type2_atoms, R.interesting_atoms

    def explore(q):
        c = text[q]
        nexts = []
        if c == OPEN_Q or is_id_first(c):
            m = RE_LEAN_NAME.match(text, q)
            if m is None:
                return
            ident = m.end()
            nexts.append(ident)
            if marks[q] != NAME_START and not (q > 0 and text[q - 1] == "." and is_projection(text, q - 1)):
                comps = lean_components(m.group())
                if interesting(comps, R):
                    out.append((q, ".".join(comps)))
            for L in R.type2_lengths.get(c, ()):
                if L < ident - q:
                    break
                x = text[q:q + L]
                if len(x) == L and x in type2_atoms:
                    nexts.append(q + L)
                    if x in interesting_atoms:
                        out.append((q, x))
        elif c in DIGITS:
            nexts.append(number_end(text, q))
            if c != "0":
                nexts.append(RE_DIGITS.match(text, q).end())
        else:
            for L in R.atom_lengths.get(c, ()):
                x = text[q:q + L]
                if len(x) == L and x in atoms:
                    nexts.append(q + L)
                    if x in interesting_atoms and not (marks[q] == SYM_START and lexer_symbol(text, q, R) == x):
                        out.append((q, x))
        for e in nexts:
            if e < n and marks[e] == INSIDE and e not in seen:
                seen.add(e)
                todo.append(e)

    for q in starts:
        explore(q)
        while todo:
            explore(todo.pop())
    return out


def _quote_hazard(text, s, e):
    """Is there, in text[s:e] outside guillemets, a single quote that Lean could take for the
    start of a character literal: followed by a backslash, or by one character other than a
    single quote and then a single quote?"""
    i = text.find("'", s, e)
    while i >= 0:
        q = text.rfind(OPEN_Q, s, i)
        if q >= 0 and text.find(CLOSE_Q, q, i) < 0:          # inside guillemets
            i = text.find(CLOSE_Q, i, e)
            if i < 0:
                return False
        else:
            a, b = text[i + 1:i + 2], text[i + 2:i + 3]
            if a == "\\" or (a not in ("", "'") and b == "'"):
                return True
        i = text.find("'", i + 1, e)
    return False


class _Notation:
    """The state of a notation command while its tokens up to "=>" are read."""
    def __init__(self, line, word):
        self.line, self.word, self.count = line, word, 0


def check_text(path, text, R=None, blob=None, hits=None, sink=None):
    """Violations (rule, line, word, message) of one file; blob is its git blob id.  If hits is
    given (anything with append), the occurrences of restricted words are appended to it as
    (word, line): the limits of that rule hold for all files together, so cmd_check applies
    them.  If sink is given, each violation is passed to sink(rule, line, word, message) as it
    is found and nothing is returned, so that the memory needed does not grow with their number."""
    R = R or rules()
    found = []
    add = sink if sink is not None else (lambda *v: found.append(v))
    frozen = False
    if path in R.frozen:
        if blob == R.frozen[path]:
            frozen = True
        else:
            add("frozen", 1, path, "a frozen file must be byte for byte as in record 8 (blob %s)" % R.frozen[path])
    strict = not frozen         # the rules on how the text is read: layout, literal, notation, reading
    n = len(text)
    lx = Lexer(text, R)
    state = {"line": 1, "pos": 0}

    def line_at(off):
        if off >= state["pos"]:
            return state["line"] + text.count("\n", state["pos"], off)
        return text.count("\n", 0, off) + 1

    if strict:
        def on_comment(i):
            if i > 0 and text[i - 1] not in SPACE:
                add("layout", line_at(i), text[i:i + 2], "a comment must begin at the start of a line or after a space")
            if text.startswith("/-", i) and text[i + 2:i + 3] in ("-", "!"):
                # Lean reads /-- and /-! as tokens and then skips white space and comments before
                # the text of the doc comment, so a doc comment that begins with a comment ends
                # elsewhere for Lean than for the lexer.
                k = i + 3
                while k < n and text[k] in SPACE:
                    k += 1
                if text.startswith("--", k) or text.startswith("/-", k):
                    add("layout", line_at(k), text[k:k + 2], "a doc comment may not begin with a comment")
        lx.on_comment = on_comment
        marks = bytearray(n + 1)
        starts = []
    p1 = p2 = None              # the two tokens before this one
    option = None               # (line, state, name) while reading "set_option NAME VALUE"
    notation = None             # a notation command up to its "=>"
    for t in lx.tokens():
        kind, s, e = t[0], t[1], t[2]
        line = state["line"] + text.count("\n", state["pos"], s)
        state["line"], state["pos"] = line, s
        if option is not None:
            for v in _option_step(option, t, text, R):
                add(*v)
            option = (option[0], 1, ".".join(t[4]) if t[0] == "word" else None) if option[1] == 0 else None
        if strict:
            if kind in ("word", "symbol", "number"):
                marks[s] = NAME_START if kind == "word" else SYM_START if kind == "symbol" else OTHER_START
                marks[s + 1:e] = bytes([INSIDE]) * (e - s - 1)
                starts.append(s)
            elif kind == "dotword":
                marks[s] = OTHER_START
                marks[s + 1] = NAME_START
                marks[s + 2:e] = bytes([INSIDE]) * (e - s - 2)
                starts.append(s); starts.append(s + 1)
            if kind == "string":
                lit = text[s:e]
                if text[s] in "\"r" and s > 0 and text[s - 1] not in SPACE:
                    add("layout", line, lit[:40], "a string literal must begin at the start of a line or after a space")
                if text[s] == "r":
                    add("literal", line, lit[:40], "raw string literals are not permitted")
                if "{" in lit or "}" in lit:
                    add("literal", line, lit[:40], "a string literal may not contain a brace (Lean reads a brace "
                        "in some strings as the start of code)")
            elif kind == "char":
                add("literal", line, text[s:e], "character literals are not permitted")
            else:
                if kind == "symbol" and ("-" in text[s:e] or "/" in text[s:e]):
                    seg = text[s:e + 1]
                    if any(0 <= seg.find(m) < e - s for m in ("--", "/-")):
                        add("layout", line, text[s:e], "Lean may read a comment here: -- and /- may occur only "
                            "where a comment begins, after a space")
                if "'" in text[s:e] and _quote_hazard(text, s, e):
                    add("literal", line, text[s:e][:40], "Lean may read a character literal here (a single quote "
                        "followed by one character and a single quote, or by a backslash)")
            if notation is not None:
                notation = _notation_step(notation, t, text, R, add, line)
        if kind in ("word", "namelit", "dotword"):
            comps = strip_root(t[4]) if kind != "dotword" else list(t[4])
            field = kind == "dotword" and is_projection(text, s)     # (f x).le: a field, not a keyword
            if kind != "namelit" and lean_single(comps):
                w = comps[0]
                if hits is not None and w in R.restricted and not field:
                    hits.append((w, line))
                if w in R.banned_tactics:
                    add("tactic", line, w, "tactic not on the allowed list")
                if w in R.banned_words and not frozen:
                    add("metaprogram", line, w, "keyword that defines syntax or runs code")
                if kind == "word" and w == "set_option":
                    option = (line, 0, None)
                if kind == "word" and strict and w in NOTATION_WORDS and notation is None:
                    notation = _Notation(line, w)
            if kind == "namelit" and BACKQUOTE in R.banned_words and not frozen:
                add("metaprogram", line, text[s:e], "quoted name (metaprogramming)")
            if not frozen and not _module_name(p1, p2):
                p = banned_name(comps, R)
                if p:
                    add("metaprogram", line, ".".join(comps), "name of the metaprogramming API (%s)" % p)
        elif kind == "symbol":
            sym = text[s:e]
            if sym in R.banned_tactics:
                add("tactic", line, sym, "tactic not on the allowed list")
            if sym in R.banned_words and not frozen:
                add("metaprogram", line, sym, "keyword that defines syntax or runs code")
        p2, p1 = p1, t
    if option is not None:
        for v in _option_step(option, None, text, R):
            add(*v)
    if notation is not None:
        add("notation", notation.line, notation.word, "a notation command must reach \"=>\"")
    if strict:
        for off, word in reading_problems(text, starts, marks, R):
            add("reading", line_at(off), word, "Lean can read this as a token of its own here, while the lexer "
                "reads it as part of a longer token (it depends on the notation in scope); separate it with a space")
    errs = [("lexical", text.count("\n", 0, off) + 1, "", msg) for off, msg in lx.errors]
    if lx.error_count > len(lx.errors):
        errs.append(("lexical", 0, "", "%d further lexical errors" % (lx.error_count - len(lx.errors))))
    if sink is not None:
        for v in errs:
            sink(*v)
        return None
    return errs + found


def _notation_step(notation, t, text, R, add, line):
    """One token after a notation command: the new state, or None when the command is read.
    Between the command and its "=>" only string literals (the atoms, which must be on the list
    of allowed atoms), names, numerals and the symbols of NOTATION_SYMBOLS may occur."""
    kind, s, e = t[0], t[1], t[2]
    tx = text[s:e]
    notation.count += 1
    if kind == "symbol" and tx == "=>":
        return None
    if notation.count > MAX_NOTATION_TOKENS:
        add("notation", notation.line, notation.word, "a notation command must reach \"=>\" within %d tokens"
            % MAX_NOTATION_TOKENS)
        return None
    if kind == "string":
        body = tx[1:-1] if len(tx) >= 2 and tx[0] == '"' and tx[-1] == '"' else None
        atom = body.strip(SPACE) if body is not None and "\\" not in body else ""
        if not atom or any(c in SPACE for c in atom):
            add("notation", line, tx[:40], "a notation atom must be a plain string literal of one atom without "
                "a backslash")
        elif atom not in R.allowed_atoms:
            add("notation", line, atom[:40], "notation atom not on the list of permitted atoms "
                "(judge/tokens/allowed_atoms.txt)")
        return notation
    if kind in ("word", "number") or (kind == "symbol" and tx in NOTATION_SYMBOLS):
        return notation
    add("notation", line, tx[:40], "not permitted in a notation command before \"=>\"")
    return None


def _module_name(p1, p2):
    """Is the current token a module name of an import: after "import" or "import all"?"""
    def word(t, w):
        return t is not None and t[0] == "word" and t[4] == [w]
    return word(p1, "import") or (word(p1, "all") and word(p2, "import"))


def _option_step(option, t, text, R):
    """One step of reading set_option NAME VALUE: state 0 expects the name, state 1 the value."""
    where, state, name = option
    if state == 0:
        if t is None or t[0] != "word":
            return [("option", where, "set_option", "set_option must be followed by an option name")]
        name = ".".join(t[4])
        if name not in R.options:
            return [("option", where, name, "option not on the list of permitted options")]
        return []
    if name is None or name not in R.options:
        return []
    kind, lo, hi = R.options[name]
    v = text[t[1]:t[2]] if t is not None else ""
    if kind == "nat":
        if t is None or t[0] != "number" or not (v.isascii() and v.isdigit()):
            return [("option", where, name, "the value must be a decimal numeral")]
        if not int(lo) <= int(v) <= int(hi):
            return [("option", where, "%s %s" % (name, v), "the value must be between %s and %s" % (lo, hi))]
    elif t is None or t[0] != "word" or v not in (lo, hi):
        return [("option", where, "%s %s" % (name, v[:40]), "the value must be %s" % " or ".join(sorted({lo, hi})))]
    return []


# ----------------------------------------------------------------------------- sources
class SourceError(Exception):
    """The files could not be read: an error of this tool or of its caller (exit status 3)."""


class InputError(SourceError):
    """The files themselves break a limit of this tool or are not regular files (exit status 2)."""


def git_blob_id(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def _git(repo, args, data=None):
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_TERMINAL_PROMPT": "0", "HOME": "/nonexistent", "LC_ALL": "C"}
    p = subprocess.run(["git", "--no-pager", "-c", "core.quotePath=false", "-C", repo] + args,
                       input=data, capture_output=True, env=env)
    if p.returncode != 0:
        raise SourceError("git %s failed: %s" % (args[0], p.stderr.decode("utf-8", "replace")[:300]))
    return p.stdout


def _limits(sizes):
    total = 0
    for size in sizes:
        total += size
        if size > MAX_FILE_BYTES or total > MAX_TOTAL_BYTES:
            raise InputError("the files exceed the size limits (%d bytes per file, %d in total)"
                              % (MAX_FILE_BYTES, MAX_TOTAL_BYTES))


def files_from_git(repo, rev, path):
    """(relative path, bytes) of the .lean blobs below path in commit rev, sorted by path."""
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/@^~-]{0,200}", rev) or ".." in rev:
        raise SourceError("unusual revision name")
    path = path.rstrip("/")
    if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*", path) or ".." in path.split("/"):
        raise SourceError("unusual path")
    raw = _git(repo, ["ls-tree", "-r", "-z", "--full-tree", rev + "^{commit}", "--", path])
    entries = []
    for item in raw.split(b"\0"):
        if not item:
            continue
        meta, p = item.split(b"\t", 1)
        mode, kind, oid = meta.decode("ascii").split(" ")
        p = p.decode("utf-8", "surrogateescape")
        if not p.startswith(path + "/") or not p.endswith(".lean"):
            continue
        if kind != "blob" or mode not in ("100644", "100755"):
            raise InputError("%s is not a regular file (mode %s)" % (ascii(p), mode))
        entries.append((p[len(path) + 1:], oid))
        if len(entries) > MAX_FILES:
            raise InputError("more than %d files" % MAX_FILES)
    if not entries:
        return []
    req = "".join(o + "\n" for _, o in entries).encode()
    _limits(int(line.split()[2]) for line in _git(repo, ["cat-file", "--batch-check"], req).split(b"\n")[:len(entries)])
    blob = _git(repo, ["cat-file", "--batch"], req)
    out = []; pos = 0
    for p, oid in entries:
        nl = blob.index(b"\n", pos)
        size = int(blob[pos:nl].split()[2])
        out.append((p, blob[nl + 1:nl + 1 + size]))
        pos = nl + 1 + size + 1
    out.sort(key=lambda x: x[0].encode("utf-8", "surrogateescape"))
    return out


def files_from_dir(top):
    """(relative path, bytes) of the .lean files below top, sorted by path."""
    if not os.path.isdir(top) or os.path.islink(top):
        raise SourceError("not a directory")
    found = []; todo = [""]
    while todo:
        rel = todo.pop()
        with os.scandir(os.path.join(top, rel)) as it:
            entries = sorted(it, key=lambda e: e.name)
        for e in entries:
            r = rel + "/" + e.name if rel else e.name
            st = e.stat(follow_symlinks=False)
            if stat.S_ISDIR(st.st_mode):
                if r != ".lake":
                    todo.append(r)
            elif r.endswith(".lean"):
                if not stat.S_ISREG(st.st_mode):
                    raise InputError("%s is not a regular file" % ascii(r))
                found.append((r, st.st_size))
                if len(found) > MAX_FILES:
                    raise InputError("more than %d files" % MAX_FILES)
    _limits(size for _, size in found)
    out = []
    for r, _ in found:
        with open(os.path.join(top, r), "rb") as f:
            data = f.read(MAX_FILE_BYTES + 1)
        _limits([len(data)])
        out.append((r, data))
    out.sort(key=lambda x: x[0].encode("utf-8", "surrogateescape"))
    return out


def decode(data):
    """The text of a file, and whether it is valid UTF-8 (invalid bytes become U+FFFD)."""
    try:
        return data.decode("utf-8"), True
    except UnicodeDecodeError:
        return data.decode("utf-8", "replace"), False


def show(s):
    t = s if re.fullmatch(r"[A-Za-z0-9_./ -]*", s) else ascii(s)
    return t if len(t) <= 120 else t[:117] + "..."


# ----------------------------------------------------------------------------- commands
def cmd_count(files, R):
    per_file = {}; kinds = dict.fromkeys(KINDS, 0); problems = []
    for path, data in files:
        text, ok = decode(data)
        total, k, nerr, errs = count_text(text, R)
        per_file[path] = total
        for key in KINDS:
            kinds[key] += k[key]
        if not ok:
            problems.append({"file": path, "message": "not valid UTF-8"})
        if nerr:
            problems.append({"file": path, "errors": nerr, "first": [{"offset": o, "message": m} for o, m in errs[:3]]})
    return {"board": "tokens", "total": sum(per_file.values()), "kinds": kinds, "files": len(per_file),
            "per_file": per_file, "lexical_problems": problems}


class Uses:
    """The occurrences of the restricted words in all files: per word the number, the first
    few places and the place of the first occurrence beyond its limit.  Memory does not grow
    with the number of occurrences.  Set path before the occurrences of each file."""
    SHOWN = 6

    def __init__(self, R):
        self.R = R; self.path = None
        self.count = {}; self.first = {}; self.over = {}

    def append(self, item):
        word, line = item
        c = self.count.get(word, 0) + 1
        self.count[word] = c
        if c <= self.SHOWN:
            self.first.setdefault(word, []).append("%s:%d" % (self.path, line))
        if c == self.R.restricted[word] + 1:
            self.over[word] = (len(self.over), self.path, line)

    def violations(self):
        """(path, rule, line, word, message): one per word over its limit, at its first
        occurrence beyond the limit, in the order in which those were found."""
        out = []
        for word, (_, path, line) in sorted(self.over.items(), key=lambda kv: kv[1][0]):
            total = self.count[word]
            out.append((path, "restricted", line, word,
                        "occurs %d times in the proof; at most %d are permitted (as in record 8); it occurs at %s%s"
                        % (total, self.R.restricted[word], ", ".join(self.first[word]),
                           ", ..." if total > self.SHOWN else "")))
        return out


def restricted_violations(seen, R):
    """The violations of the rule on restricted words from a list of occurrences (path, word,
    line) in the order of the paths and lines (for tests and small inputs)."""
    uses = Uses(R)
    for path, word, line in seen:
        uses.path = path
        uses.append((word, line))
    return uses.violations()


def cmd_check(files, R):
    """The rules on all files.  At most MAX_LISTED violations are kept with their details; all
    are counted.  Memory does not grow with the number of violations."""
    listed = []; counts = {}; by_file = {}
    uses = Uses(R)

    def record(path, rule, line, word, msg):
        counts[rule] = counts.get(rule, 0) + 1
        f = by_file.setdefault(path, {})
        f[rule] = f.get(rule, 0) + 1
        if len(listed) < MAX_LISTED:
            listed.append({"rule": rule, "file": path, "line": line, "word": word, "message": msg})

    for path, data in files:
        text, ok = decode(data)
        if not ok:
            record(path, "lexical", 0, "", "not valid UTF-8")
        uses.path = path
        check_text(path, text, R, git_blob_id(data), uses,
                   lambda rule, line, word, msg, path=path: record(path, rule, line, word, msg))
    for v in uses.violations():
        record(*v)
    return {"board": "tokens", "ok": not counts, "violations": listed, "counts": counts,
            "by_file": by_file, "files": len(files),
            "restricted": {w: {"uses": uses.count.get(w, 0), "limit": n} for w, n in sorted(R.restricted.items())}}


class Parser(argparse.ArgumentParser):
    """Bad arguments are an error of the caller: exit status 3, not 2."""
    def error(self, message):
        self.print_usage(sys.stderr)
        sys.stderr.write("flttokens: %s\n" % message)
        sys.exit(3)


def main(argv=None):
    ap = Parser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["count", "check", "tokens", "words"])
    ap.add_argument("file", nargs="?", help="for tokens: the file")
    ap.add_argument("--dir")
    ap.add_argument("--repo")
    ap.add_argument("--rev")
    ap.add_argument("--path", default="proof-tokens")
    ap.add_argument("--list", help="for words: a file with one word per line (first tab-separated field)")
    ap.add_argument("--json")
    a = ap.parse_args(argv)
    try:
        return run(a, ap)
    except SystemExit:
        raise
    except BaseException as e:          # MemoryError, an unreadable rule file, a bug: never a verdict
        sys.stderr.write("flttokens: internal error: %s\n" % show(type(e).__name__ + ": " + str(e)))
        return 3


def run(a, ap):
    R = rules()
    if a.command == "tokens":
        if not a.file:
            ap.error("tokens needs a FILE")
        with open(a.file, "rb") as f:
            text, _ = decode(f.read(MAX_FILE_BYTES + 1))
        lx = Lexer(text, R)
        for t in lx.tokens():
            print("%s\t%d\t%d\t%d\t%s" % (kind_of(t, R) if t[0] == "word" else t[0], t[1], t[2], t[3],
                                          json.dumps(text[t[1]:t[2]], ensure_ascii=True)))
        for off, msg in lx.errors:
            print("error\t%d\t%s" % (off, msg))
        return 0
    try:
        if a.dir and not a.repo and not a.rev:
            files = files_from_dir(a.dir)
        elif a.repo and a.rev and not a.dir:
            files = files_from_git(a.repo, a.rev, a.path)
        else:
            ap.error("give either --dir DIR or --repo GITDIR --rev REV")
    except InputError as e:
        print("flttokens: %s" % show(str(e)), file=sys.stderr)
        return 2
    except (SourceError, OSError, ValueError) as e:
        print("flttokens: cannot read the files: %s" % show(str(e)), file=sys.stderr)
        return 3
    if a.command == "count":
        report = cmd_count(files, R)
        print("tokens: %d in %d files (%s)" % (report["total"], report["files"],
              ", ".join("%s %d" % (k, report["kinds"][k]) for k in KINDS)))
        rc = 0
    elif a.command == "check":
        report = cmd_check(files, R)
        for v in report["violations"]:
            print("%s: %s:%d: %s: %s" % (v["rule"], show(v["file"]), v["line"], show(v["word"]), v["message"]))
        print("flttokens check: %s" % ("ok" if report["ok"] else "%d violation(s): %s" % (
            sum(report["counts"].values()), ", ".join("%s %d" % kv for kv in sorted(report["counts"].items())))))
        rc = 0 if report["ok"] else 1
    else:
        if not a.list:
            ap.error("words needs --list FILE")
        with open(a.list, encoding="utf-8") as f:
            want = set(l.rstrip("\n").split("\t")[0] for l in f if l.strip() and not l.startswith("# "))
        seen = {}
        for path, data in files:
            text, _ = decode(data)
            for t in Lexer(text, R).tokens():
                if t[0] == "word" and len(t[4]) == 1:
                    w = t[4][0]
                elif t[0] == "symbol":
                    w = text[t[1]:t[2]]
                else:
                    continue
                if w in want:
                    seen[w] = seen.get(w, 0) + 1
        report = {"occurring": dict(sorted(seen.items()))}
        for w, c in sorted(seen.items()):
            print("%s\t%d" % (w, c))
        rc = 0
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            f.write(json.dumps(report, indent=1, sort_keys=True, ensure_ascii=True) + "\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())
