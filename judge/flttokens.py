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
delimiters included; every other token counts 1.  Comments count nothing, and neither do the
tokens that only say what a file imports and what it shows to other files, so that a score never
improves by importing more than is needed or by leaving the module system:
  header       at the start of a file, "module" and the import lines (each "public", "meta",
               "import", "all" and the name of the module)
  section      directly after the header, one "section" that follows "public" or "public meta",
               with or without "@[expose]" before it (the "public section" of a module)
  visibility   anywhere, the words "public", "private" and "meta", written without guillemets,
               and the three tokens of "@[expose]".  The three words are keywords of the base, so
               none of them can be used as a name; "expose" is not, and is free only in that form

THE RULES (check), on every .lean file, with the data in judge/tokens/:
  lexical      the file is valid UTF-8 and lexes without error (no unterminated comment, string,
               raw string, quoted name or interpolated string, no malformed character literal)
  vocabulary   no word of the base (base_words.txt: every atom of the syntax of the base, of
               every category, that contains a letter or begins with "#", and every registered
               attribute) occurs unless record 8 uses it outside the frozen files
               (allowed_words.txt); not applied inside a frozen file.  A word occurs at a place
               where Lean begins an identifier: the start of a name of the lexer, the start of a
               dot word (".simp" is the focusing dot and simp; "(h x).le" a field), and inside a
               name each component after a field index ("h.1.mono": h, the index 1, mono); the
               word is the identifier there if it has one component (after dropping a leading
               _root_ and guillemets).  An atom that begins like a name (eval%, Type*) occurs at
               such a place if it is at least as long as the identifier there, as Lean reads it;
               a symbol of the lexer occurs as itself
  metaprogram  no token is a word of banned_words.txt (the backquote also as the start of a
               quoted name; the words native and config, through which decide compiles and runs
               code natively, and oracle and preprocessors, through which linarith runs code
               given as a value, among them), and no name read from a place of rule
               vocabulary, other than a module name directly after "import" or "import all",
               equals an entry of banned_names.txt or begins with one followed by a dot (after
               dropping a leading _root_); not applied inside a frozen file
  frozen       a file at a path of frozen_files.txt has exactly the git blob id given there
  option       "set_option", at any place of rule vocabulary (so after a dot, in a term, a tactic,
               conv or "open ... in" as well), ends its name and is followed by an option of
               options.txt, written as one name, and a permitted value
  restricted   a word of restricted_words.txt occurs, at the places of rule vocabulary, at most as
               many times in all the files together, frozen files included, as the file says: as
               often as in record 8.  These are the words that record 8 uses only as names,
               never in their role, among the keywords of tactic mode, conv mode, grind mode,
               attributes and commands (hint, bound, trace, init, ...); make_restricted.py takes
               them from Lean's own reading of record 8.  The violation names the file and line
               of the first occurrence beyond the limit, in the order of the paths.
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
               notation commands of record 8 declare.  From its keyword up to the next word that
               begins a command (theorem, lemma, def, example, abbrev, namespace, section, end,
               variable, universe, structure, inductive, mutual, attribute, a notation command,
               and instance or class outside the attribute brackets "@[" ... "]"), written
               without guillemets directly after white space, or the end of the file, neither
               "by" nor the assumption brackets occur: a notation abbreviates a term and is never
               a tactic
  reading      with any of the atoms of the base (base_tokens.txt, every scoped notation) and of
               allowed_atoms.txt in Lean's token table, Lean never begins a token that a rule
               looks at (a word of the vocabulary that is not allowed, a restricted word, a
               banned name, set_option, a notation command, by) where the lexer does not begin
               the same token (for instance after an atom that ends with a letter, as in the
               base's "->r" followed directly by a word); the check follows every way in which
               Lean's tokenizer can split the text, after every dot too
"""
import argparse, bisect, hashlib, json, os, re, stat, subprocess, sys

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
RE_CLOSE_Q = re.compile(CLOSE_Q)
RE_QUOTE_GUIL = re.compile("[%s%s']" % (OPEN_Q, CLOSE_Q))
INTERPOLATING_WORDS = frozenset(["throwError", "throwErrorAt", "dbg_trace"])
SPACE = " \t\r\n"
# The commands that declare notation atoms (all of them are among the 40 permitted commands).
NOTATION_WORDS = frozenset(["notation", "infix", "infixl", "infixr", "prefix", "postfix"])
# The openers of a tactic block that the vocabulary permits: "by", and the assumption brackets
# (U+2039 ... U+203A, short for "by assumption").  None may occur in a notation command (rule
# notation), so that a notation is an abbreviation of a term and never a tactic.
TACTIC_OPENERS = frozenset(["by", chr(0x2039)])
# Keywords that begin a command.  The body of a notation command, after its "=>", ends at the
# latest at the next of these words, read as a word token without guillemets directly after white
# space (so that Lean begins a token there too, whatever atoms are in scope), or at the end of the
# file.  In the base, the words of NOTATION_END_WORDS are keywords only of the category command,
# except instance and class (ATTRIBUTE_END_WORDS), which are also attributes: inside a term they
# can stand only in the attribute brackets "@[ ... ]" of a let rec or where declaration.  So
# these two end the body only outside such brackets.
ATTRIBUTE_END_WORDS = frozenset(["instance", "class"])
NOTATION_END_WORDS = NOTATION_WORDS | ATTRIBUTE_END_WORDS | frozenset(
    "theorem lemma def example abbrev namespace section end variable universe structure inductive "
    "mutual attribute".split())
ATTRIBUTE_OPEN = "@["
# Words that no rule bans but that the rules read, so that Lean must never read one of them
# where the lexer reads none (rule reading).
SPECIAL_WORDS = NOTATION_WORDS | frozenset(["set_option", "import"]) | TACTIC_OPENERS
# What may stand between a notation command and its "=>", besides string literals (the atoms)
# and names (variables, precedences, priorities): ":42", ":max", "(name := x)", "(priority := high)".
NOTATION_SYMBOLS = frozenset([":", "(", ")", ":=", "+", "-", ","])
MAX_NOTATION_TOKENS = 100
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
    def __init__(self, allowed_atoms=None, allowed_words=None):
        """allowed_atoms: the atoms that notation commands may declare, instead of those of
        allowed_atoms.txt (make_atoms.py, which writes that file, passes an empty set);
        allowed_words: the words of the vocabulary that may be used, instead of those of
        allowed_words.txt (make_vocabulary.py, which writes that file, passes an empty set)."""
        tokens = read_list("base_tokens.txt")
        self.symbols = set(t for t in tokens if len(t) >= 2 and not is_id_first(t[0])
                           and t[0] not in DIGITS + '"' + OPEN_Q)
        lengths = {}
        for t in self.symbols:
            lengths.setdefault(t[0], set()).add(len(t))
        self.sym_lengths = {c: sorted(ls, reverse=True) for c, ls in lengths.items()}
        # The vocabulary (rule vocabulary): every word-like atom of the base, of every syntax category
        # (base_words.txt), and the ones that record 8 uses outside the frozen files
        # (allowed_words.txt); the others are banned outside the frozen files.
        self.base_words = {w: where.split(",") for w, where in read_list("base_words.txt", 2)}
        self.allowed_words = frozenset(read_list("allowed_words.txt") if allowed_words is None else allowed_words)
        self.banned_vocabulary = frozenset(self.base_words) - self.allowed_words
        # words that the score counts as keywords (statistics only): the words of the token table
        # and the leading and trailing keywords of tactic mode and conv mode
        self.keywords = frozenset(t for t in tokens if is_word(t)) | frozenset(
            w for w, where in self.base_words.items() if is_word(w) and ("tactic" in where or "conv" in where))
        banned = dict(read_list("banned_words.txt", 2))
        self.banned_words = frozenset(banned)
        self.banned_reasons = banned         # the reason given in the file, for the message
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
        self.interesting_words = (self.banned_vocabulary | self.banned_words | frozenset(self.restricted)
                                  | SPECIAL_WORDS)
        self.interesting_atoms = frozenset(a for a in self.atoms if a in self.interesting_words)
        self.banned_name_depth = max((len(p) for p in self.banned_names), default=1)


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


VISIBILITY_WORDS = frozenset(["public", "private", "meta"])
EXPOSE = ("@[", "expose", "]")


def scored(text, tokens):
    """(token, what it counts in the score) for every token of a text, in order: its charge, or 0
    for the header, the section of a module and visibility (THE SCORE, at the top of this file).
    It looks a few tokens ahead and keeps no others."""
    tokens = iter(tokens)
    ahead = []

    def at(k):
        """The text of the k-th token from here if it is short, otherwise or past the end ""."""
        while len(ahead) <= k:
            t = next(tokens, None)
            if t is None:
                return ""
            ahead.append(t)
        _, start, end = ahead[k][:3]
        return text[start:end] if end - start <= 8 else ""

    def expose(k):
        return all(at(k + i) == s for i, s in enumerate(EXPOSE))

    def free(k):
        out = [(t, 0) for t in ahead[:k]]
        del ahead[:k]
        return out

    if at(0) == "module":
        yield from free(1)
    while True:
        k = 0
        for w in ("public", "meta"):
            k += at(k) == w
        if at(k) != "import":
            break
        k += 1
        k += at(k) == "all"
        at(k)
        if len(ahead) <= k or ahead[k][0] != "word":
            break
        yield from free(k + 1)
    k = len(EXPOSE) if expose(0) else 0
    if at(k) == "public":
        k += 1
        k += at(k) == "meta"
        if at(k) == "section":
            yield from free(k + 1)
    while True:
        first = at(0)
        if not ahead:
            return
        if first in VISIBILITY_WORDS:
            yield from free(1)
        elif first == EXPOSE[0] and expose(0):
            yield from free(len(EXPOSE))
        else:
            t = ahead.pop(0)
            yield t, t[3]


def count_text(text, R=None):
    """(score, charges by kind, number of lexical errors, first errors) of one text."""
    R = R or rules()
    lx = Lexer(text, R)
    kinds = dict.fromkeys(KINDS, 0)
    for t, cost in scored(text, lx.tokens()):
        kinds[kind_of(t, R)] += cost
    return sum(kinds.values()), kinds, lx.error_count, lx.errors


# ----------------------------------------------------------------------------- the rules
def strip_root(comps):
    """The components without the leading _root_ components (at least the last one is kept)."""
    k = 0
    while k < len(comps) - 1 and comps[k] == "_root_":
        k += 1
    return comps[k:] if k else comps


def banned_name(comps, R):
    comps = tuple(strip_root(list(comps)))
    for p in R.banned_names:
        if comps[:len(p)] == p:
            return ".".join(p)
    return None


def lean_single(comps):
    """Does Lean read a name of the lexer with these components as one identifier of a single
    component (h of h.1.2, where .1 and .2 are field indices for Lean)?"""
    return len(comps) == 1 or comps[1].isdigit()


def name_parts(text, s, e):
    """The components of the name text[s:e] (a word token, or a dot word token after its dot):
    [(start, end, component, numeric)], the guillemets of a quoted component removed."""
    out = []; j = s
    while j < e:
        c = text[j]
        if c == OPEN_Q:
            k = text.find(CLOSE_Q, j + 1, e)
            out.append((j, k + 1, text[j + 1:k], False)); j = k + 1
        elif c in DIGITS:
            k = RE_DIGITS.match(text, j).end()
            out.append((j, k, text[j:k], True)); j = k
        else:
            k = RE_ID_REST.match(text, j + 1).end()
            out.append((j, k, text[j:k], False)); j = k
        j += 1                  # the dot between two components
    return out


def lean_places(parts):
    """Where Lean begins an identifier inside a name of the lexer: [(i, j)], the identifier that
    consists of parts[i:j].  Lean's identifier goes on over every dot that is followed by a name
    start or a guillemet, and ends before a dot that is followed by a digit; after the field index
    (fieldIdx) the next component begins a token of its own.  So h.1.mono is the identifier h, the
    field index 1 and the identifier mono, and the dot word .mono is the dot and the identifier
    mono."""
    out = []; i = 0; n = len(parts)
    while i < n:
        if parts[i][3]:
            i += 1
            continue
        j = i + 1
        while j < n and not parts[j][3]:
            j += 1
        out.append((i, j)); i = j
    return out


def word_places(text, R):
    """({offset: end}, {offset: symbol}): where the word rules look at an identifier (the start of
    a name or dot word of the lexer, and each place inside one after a field index), with the
    end of the identifier that Lean reads there, and the symbols of the lexer.  For
    compare_reading.py, which checks them against Lean's own reading."""
    places, symbols = {}, {}
    for t in Lexer(text, R).tokens():
        kind, s, e = t[0], t[1], t[2]
        if kind in ("word", "dotword"):
            parts = name_parts(text, s + 1 if kind == "dotword" else s, e)
            for i, j in lean_places(parts):
                places[parts[i][0]] = parts[j - 1][1]
        elif kind == "symbol":
            symbols[s] = text[s:e]
    return places, symbols


def lexer_symbol(text, q, R):
    """The symbol that the lexer reads at q (outside interpolated strings)."""
    for L in R.sym_lengths.get(text[q], ()):
        s = text[q:q + L]
        if len(s) == L and s in R.symbols:
            return s
    return text[q]


def reading_problems(text, starts, marks, R):
    """[(offset, word)]: the places where Lean, with some of the atoms of R.atoms in its token
    table, can begin a token that a rule looks at (a banned, restricted or special word, a banned
    name, a banned atom, a tactic block opener) where the lexer begins no such token.

    starts: the offsets where the lexer begins a token of code, and the places inside a name where
    Lean begins an identifier (lean_places); marks: per offset NAME_START (where the word rules
    look at the identifier and the atoms that begin like a name), SYM_START, OTHER_START, INSIDE
    (strictly inside a token of code) or 0.  Lean is assumed to be able to begin a token wherever
    the lexer does; from there every way in which Lean's tokenizer can continue is followed (an
    identifier as long as possible, or any atom of R.atoms that matches, if it is at least as long;
    a numeral, or only its digits as a field index), and every position strictly inside a token of
    the lexer that is reached is explored in the same way.  An identifier is looked at wherever it
    begins, after a dot too: the field after a closing bracket is a token of its own for Lean.
    Each position is explored once, and each exploration costs time bounded by the length of the
    identifier or numeral that begins there (a quoted component is skipped with a search in the
    sorted positions of the closing guillemets), so the work is linear in the length of the text."""
    n = len(text); out = []; todo = []; seen = set()
    atoms, type2_atoms, interesting_atoms = R.atoms, R.type2_atoms, R.interesting_atoms
    closes = [m.start() for m in RE_CLOSE_Q.finditer(text)]

    def ident_end(q):
        """The end of the identifier that Lean reads from q (a name start or a guillemet), or
        None if Lean reads none there (an unterminated quoted component)."""
        j = q
        while True:
            if text[j] == OPEN_Q:
                k = bisect.bisect_right(closes, j)
                if k == len(closes):
                    return None if j == q else j - 1
                j = closes[k] + 1
            else:
                j = RE_ID_REST.match(text, j + 1).end()
            if j + 1 < n and text[j] == "." and (text[j + 1] == OPEN_Q or is_id_first(text[j + 1])):
                j += 1
                continue
            return j

    def components(q, end, limit):
        """The first components (at most limit) of the identifier text[q:end], without guillemets."""
        comps = []; j = q
        while j < end and len(comps) < limit:
            if text[j] == OPEN_Q:
                k = text.find(CLOSE_Q, j + 1, end)
                k = end if k < 0 else k
                c = text[j + 1:k]; j = k + 1
            else:
                k = RE_ID_REST.match(text, j + 1, end).end()
                c = text[j:k]; j = k
            comps.append(c)
            j += 1
        return comps

    def explore(q):
        c = text[q]
        nexts = []
        if c == OPEN_Q or is_id_first(c):
            ident = ident_end(q)
            if ident is None:
                return
            nexts.append(ident)
            if marks[q] != NAME_START:
                comps = components(q, ident, R.banned_name_depth + 1)
                if interesting(comps, R):
                    out.append((q, ".".join(comps)))
            for L in R.type2_lengths.get(c, ()):
                if L < ident - q:
                    break
                x = text[q:q + L]
                if len(x) == L and x in type2_atoms:
                    nexts.append(q + L)
                    if x in interesting_atoms and marks[q] != NAME_START:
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


def interesting(comps, R):
    """Does some rule look at a name with these components, as Lean would read it?"""
    comps = strip_root(list(comps))
    return (len(comps) == 1 and comps[0] in R.interesting_words) or banned_name(comps, R) is not None


def _quote_hazard(text, s, e):
    """Is there, in text[s:e] outside guillemets, a single quote that Lean could take for the
    start of a character literal: followed by a backslash, or by one character other than a
    single quote and then a single quote?  (One pass over the quotes and guillemets.)"""
    inside = False
    for m in RE_QUOTE_GUIL.finditer(text, s, e):
        c = m.group()
        if c == OPEN_Q:
            inside = True
        elif c == CLOSE_Q:
            inside = False
        elif not inside:
            i = m.start()
            a, b = text[i + 1:i + 2], text[i + 2:i + 3]
            if a == "\\" or (a not in ("", "'") and b == "'"):
                return True
    return False


class _Notation:
    """The state of a notation command while its tokens up to "=>" are read."""
    def __init__(self, line, word):
        self.line, self.word, self.count = line, word, 0


def check_text(path, text, R=None, blob=None, hits=None, sink=None, seen=None):
    """Violations (rule, line, word, message) of one file; blob is its git blob id.  If hits is
    given (anything with append), the occurrences of restricted words are appended to it as
    (word, line): the limits of that rule hold for all files together, so cmd_check applies
    them.  If sink is given, each violation is passed to sink(rule, line, word, message) as it
    is found and nothing is returned, so that the memory needed does not grow with their number.
    If seen is given (a dict), it counts the occurrences of the words of R.base_words, as the rule
    vocabulary finds them (make_vocabulary.py)."""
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
    body = None                 # a notation command after its "=>", up to a word that begins a command
    attr_depth = 0              # in body: the depth of brackets since an "@[" (0: outside attributes)
    vocabulary = not frozen

    def atom_rules(x, line):
        """The rules on an atom of the base that Lean reads here: x is a word of the vocabulary,
        a word-like symbol or an atom that begins like a name."""
        if seen is not None and x in R.base_words:
            seen[x] = seen.get(x, 0) + 1
        if vocabulary and x in R.banned_vocabulary:
            add("vocabulary", line, x, "a word of the base that record 8 does not use (judge/tokens/allowed_words.txt)")
        if vocabulary and x in R.banned_words:
            add("metaprogram", line, x, "%s (judge/tokens/banned_words.txt)" % R.banned_reasons[x])
        if (notation is not None or body is not None) and x in TACTIC_OPENERS:
            add("notation", line, x, "a notation may not contain a tactic block")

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
            if body is not None:
                if kind == "symbol" and (attr_depth or text[s:e] == ATTRIBUTE_OPEN):
                    # brackets are counted by their characters, so that every way of splitting
                    # the symbols into atoms gives the same depth
                    attr_depth = max(0, attr_depth + text.count("[", s, e) - text.count("]", s, e))
                elif (kind == "word" and text[s:e] in NOTATION_END_WORDS and s > 0 and text[s - 1] in SPACE
                      and not (attr_depth and text[s:e] in ATTRIBUTE_END_WORDS)):
                    body = None             # a word that begins a command ends the notation
            if notation is not None:
                command = notation
                notation = _notation_step(notation, t, text, R, add, line)
                if notation is None and kind == "symbol" and text[s:e] == "=>":
                    body = command
                    attr_depth = 0
        if kind in ("word", "dotword"):
            parts = name_parts(text, s + 1 if kind == "dotword" else s, e)
            places = lean_places(parts)
            for i, j in places:
                p = parts[i][0]
                if strict and p > s + 1:
                    marks[p] = NAME_START
                    starts.append(p)
                comps = strip_root([x[2] for x in parts[i:j]])
                ident = parts[j - 1][1]
                if len(comps) == 1:
                    w = comps[0]
                    if hits is not None and w in R.restricted:
                        hits.append((w, line))
                    atom_rules(w, line)
                    if w == "set_option":
                        if j == len(parts):
                            option = (line, 0, None)
                        else:
                            add("option", line, "set_option", "set_option must be followed by an option name")
                    if strict and w in NOTATION_WORDS and notation is None:
                        notation = _Notation(line, w)
                        body = None
                for L in R.type2_lengths.get(text[p], ()):
                    if L < ident - p:
                        break
                    x = text[p:p + L]
                    if len(x) == L and x in R.type2_atoms:
                        atom_rules(x, line)
                if not frozen and not (i == 0 and kind == "word" and _module_name(p1, p2)):
                    # the components from here on, without leading _root_, as far as a banned name
                    # can reach (so that a long name costs time linear in its length)
                    k = i
                    while k < len(parts) - 1 and parts[k][2] == "_root_" and not parts[k][3]:
                        k += 1
                    b = banned_name([x[2] for x in parts[k:k + R.banned_name_depth]], R)
                    if b:
                        add("metaprogram", line, ".".join(strip_root([x[2] for x in parts[i:j]]))[:200],
                            "name of the metaprogramming API (%s)" % b)
        elif kind == "namelit":
            if BACKQUOTE in R.banned_words and not frozen:
                add("metaprogram", line, text[s:e], "quoted name (metaprogramming)")
        elif kind == "symbol":
            atom_rules(text[s:e], line)
        p2, p1 = p1, t
    if option is not None:
        for v in _option_step(option, None, text, R):
            add(*v)
    if notation is not None:
        add("notation", notation.line, notation.word, "a notation command must reach \"=>\"")
    if strict:
        probs = sorted(reading_problems(text, starts, marks, R))
        ln, at = 1, 0
        for off, word in probs:
            ln += text.count("\n", at, off); at = off
            add("reading", ln, word, "Lean can read this as a token of its own here, while the lexer "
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
    """One step of reading set_option NAME VALUE: state 0 expects the name, state 1 the value.
    The name must be one of options.txt (an allow-list), written as one name token."""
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
        for t, cost in scored(text, lx.tokens()):
            print("%s\t%d\t%d\t%d\t%s" % (kind_of(t, R) if t[0] == "word" else t[0], t[1], t[2], cost,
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
