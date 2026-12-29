#!/usr/bin/env python3
"""
check_source.py -- validates the source of a submission, purely as data (RULES.md section 3).

  check_source.py --repo DIR --proof-dir NAME [--metadata FILE|none] [--json OUT] [--local]
      DIR is a tree containing the proof directory and the metadata file of a submission.
      NAME is the directory of a board (judge/config.json, "boards": proof, proof-axioms,
      proof-tokens, proof-cost); the same rules apply to all.  Checks every file under it, the import
      closure of the entry module and the metadata file, and prints statistics (modules,
      lines, non-blank lines, code lines, bytes, and the source tokens of
      judge/flttokens.py).  A board whose configuration names "source_rules": "flttokens"
      (the board tokens) also has the rules of flttokens.py check: allowed tactics only, no
      metaprograms, frozen files, permitted options, restricted words.  With
      "source_rules": "lines" (the board lines) it has those of lines/source_rules.py: no command that
      defines syntax, runs code or begins with #.
      The metadata file is DIR/submission.json, which is where --extract writes it.  In a
      working copy, name yours: --metadata submissions/LOGIN.json (or LOGIN.TAG.json, see
      below).  With --metadata none only the proof directory is checked.
      --local ignores NAME/.lake (Lake's build directory in a working copy).
  check_source.py --repo DIR --diff BASE HEAD [--metadata-name LOGIN]
      DIR is a git repository.  Checks that the commits BASE and HEAD differ only in
      permitted paths (Lean modules under the proof directories, and one metadata file
      submissions/LOGIN.json or submissions/LOGIN.TAG.json that HEAD adds or modifies) and
      that the permitted paths of HEAD are regular files.  If a proof directory changed,
      there must be such a metadata file (it names who the record is credited to).  Reports
      which proof directories changed ("boards") and the metadata file.  Reads commits and
      trees only.
      With --metadata-name (the gate of a pull request passes the GitHub login of its
      author), the LOGIN of that file must be the login given, compared without regard to
      the case of letters, as GitHub compares logins.  A login that cannot be the LOGIN of
      such a file is refused.
  check_source.py --repo DIR --proof-dir NAME --extract REV DEST [--metadata BASE|parent|none]
      Writes NAME/ of commit REV into the new directory DEST from git objects (no checkout,
      no hooks or filters), refusing anything not permitted, and the metadata of the commit
      as DEST/submission.json.  The metadata is the one file under submissions/ that REV
      adds or modifies: relative to the commit BASE (for a pull request, its merge base),
      or relative to the first parent of REV (parent, the default: a commit of main).  A
      commit from before submissions/ existed has its metadata in submission.json at the
      top of its tree, and parent takes that file.  none writes no metadata.

Nothing from DIR is executed or imported.  The judge-owned files are compared with
judge/project/ next to THIS script, not with anything in DIR.  For a board with a base of its
own (judge/cfg.py) they, and the modules that may be imported, are those of that base.
Exit status: 0 no violation, 1 violations (listed), 2 usage or environment error.
Standard library only.
"""
import argparse, json, os, re, stat, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from cfg import board_of, for_board
from textclean import clean_text

MAX_ERRORS = 50
RE_COMPONENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*\Z")
# The metadata of a submission (submitter, models, summary) is one file of its own under
# submissions/, named after the GitHub login of the author: submissions/LOGIN.json, or
# submissions/LOGIN.TAG.json with a tag that the author chooses, so that two open pull
# requests need never change the same file, not even two of one author.  A GitHub login has
# no dot, so LOGIN is the part of the name before the first dot.  metadata_login is the whole
# rule for the name.
METADATA_DIR = "submissions"
RE_LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]{0,63}")
RE_METADATA = re.compile(METADATA_DIR + r"/(?P<login>[A-Za-z0-9][A-Za-z0-9_-]*)(?:\.(?P<tag>[A-Za-z0-9_-]{1,32}))?\.json")
MAX_NAME_CHARS = 64                 # LOGIN or LOGIN.TAG, the name without .json
MAX_METADATA_BYTES = 65536
# The first records had their metadata in this one file at the top of the repository, shared
# by all submissions.  It is also the name under which --extract writes the metadata of a
# commit, whatever the file was called.
SHARED_METADATA = "submission.json"


def metadata_login(path):
    """The LOGIN of a permitted path of a metadata file, or None if the path is not one.  path is
    the full path, as git lists it: submissions/LOGIN.json or submissions/LOGIN.TAG.json.  LOGIN
    is ASCII letters, digits, underscores and hyphens, the first a letter or a digit.  TAG is 1
    to 32 ASCII letters, digits, underscores and hyphens, and not json in any letter case (so
    that a name never ends in .json.json).  LOGIN, or LOGIN.TAG, has at most 64 characters.
    Every check of the name of a metadata file is made here."""
    m = RE_METADATA.fullmatch(path)
    if m is None or len(path) - len(METADATA_DIR) - len("/.json") > MAX_NAME_CHARS:
        return None
    if m.group("tag") is not None and m.group("tag").lower() == "json":
        return None
    return m.group("login")


def own_files(login):
    """The names that the metadata file of a pull request by the GitHub account login may have,
    for messages."""
    return "%s/%s.json or %s/%s.TAG.json" % (METADATA_DIR, login, METADATA_DIR, login)


def load_config(path=None):
    with open(path or os.path.join(HERE, "config.json"), encoding="utf-8") as f:
        return json.load(f)


def show(s):
    """An untrusted name, safe to print: bare if it is made of letters, digits, dots,
    underscores, dashes and slashes, otherwise escaped as ASCII; bounded."""
    t = s if re.fullmatch(r"[A-Za-z0-9_./-]+", s) else ascii(s)
    return t if len(t) <= 120 else t[:117] + "..."


def proof_dirs(cfg):
    """board name -> its proof directory"""
    return {b: v["proof_dir"] for b, v in cfg["boards"].items()}


def module_of_path(rel, cfg):
    """The module name of a path below a proof directory ('/' separated), or None if the path is not
    one a submission may contain.  Permitted: the entry module, modules below a permitted
    prefix, and the single modules named in the configuration."""
    if not rel.endswith(".lean"):
        return None
    parts = rel[:-5].split("/")
    if not all(RE_COMPONENT.match(p) for p in parts):
        return None
    lim = cfg["source_limits"]
    name = ".".join(parts)
    if name == cfg["entry_module"]:
        return name
    if len(parts) == 1:
        return name if name in lim["single_modules"] else None
    return name if parts[0] in lim["module_prefixes"] else None


# ----------------------------------------------------------------------------- Lean lexing
# Identifier characters, as in Lean's Init/Meta/Defs.lean.
def _letter_like(c):
    o = ord(c)
    return ((0x3b1 <= o <= 0x3c9 and o != 0x3bb) or (0x391 <= o <= 0x3a9 and o not in (0x3a0, 0x3a3))
            or 0x3ca <= o <= 0x3fb or 0x1f00 <= o <= 0x1ffe or 0x2100 <= o <= 0x214f
            or 0x1d49c <= o <= 0x1d59f or (0xc0 <= o <= 0xff and o not in (0xd7, 0xf7)) or 0x100 <= o <= 0x17f)


def _subscript(c):
    o = ord(c)
    return 0x2080 <= o <= 0x2089 or 0x2090 <= o <= 0x209c or 0x1d62 <= o <= 0x1d6a or o == 0x2c7c


def _id_first(c):
    return (c.isascii() and c.isalpha()) or c == "_" or _letter_like(c)


def _id_rest(c):
    return (c.isascii() and c.isalnum()) or c in "_'!?" or _letter_like(c) or _subscript(c)


class HeaderError(Exception):
    pass


def parse_imports(text):
    """The modules a file imports, read as Lake reads them (Lean's ParseImportsFast):

        [module] [prelude] { [public] [meta] import [all] Module.Name }

    separated by whitespace, line comments and nested block comments.  The header ends at
    the first thing that does not fit, including a doc comment.  A file without 'prelude'
    imports Init implicitly."""
    n = len(text); i = 0

    def ws(i):
        while i < n:
            c = text[i]
            if c == "\t":
                raise HeaderError("tab character in the import header")
            if c in " \r\n":
                i += 1
            elif text.startswith("--", i):
                j = text.find("\n", i)
                i = n if j < 0 else j
            elif text.startswith("/-", i) and text[i + 2:i + 3] not in ("-", "!"):
                depth = 1; i += 2
                while depth:
                    a = text.find("-/", i); b = text.find("/-", i)
                    if a < 0:
                        raise HeaderError("unterminated comment")
                    if 0 <= b < a:
                        depth += 1; i = b + 2
                    else:
                        depth -= 1; i = a + 2
            else:
                break
        return i

    def keyword(k, i):
        return ws(i + len(k)) if text.startswith(k, i) else -1

    i = ws(0)
    j = keyword("module", i)
    if j >= 0:
        i = j
    imports = []
    j = keyword("prelude", i)
    if j >= 0:
        i = j
    else:
        imports.append("Init")
    while True:
        j = i
        for k in ("public", "meta"):
            k2 = keyword(k, j)
            if k2 >= 0:
                j = k2
        j = keyword("import", j)
        if j < 0:
            break
        k2 = keyword("all", j)
        if k2 >= 0:
            j = k2
        parts = []
        while True:
            if j < n and text[j] == "«":
                e = text.find("»", j + 1)
                if e < 0:
                    raise HeaderError("unterminated identifier escape")
                parts.append(text[j + 1:e]); j = e + 1
            elif j < n and _id_first(text[j]):
                e = j + 1
                while e < n and _id_rest(text[e]):
                    e += 1
                parts.append(text[j:e]); j = e
            else:
                raise HeaderError("expected a module name after import")
            if j + 1 < n and text[j] == "." and (_id_first(text[j + 1]) or text[j + 1] == "«"):
                j += 1
            else:
                break
        imports.append(".".join(parts))
        i = ws(j)
    return imports


_SPECIAL = re.compile(r'--|/-|"|\'|«|\n')
_NONBLANK = re.compile(r"[^ \t\r\n]")
_CHAR_LIT = re.compile(r"'(?:[^\\'\n]|\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|[^\n]))'")
_IN_STRING = re.compile(r'\\|"|\n')
_IN_COMMENT = re.compile(r"-/|/-|\n")


def count_lines(text):
    """(lines, non-blank lines, code lines) of Lean source.

    A code line has a non-blank character outside comments.  Comments are line comments
    (--) and block comments (/- -/, nested; doc comments /-- -/ and /-! -/ included).
    Comment markers inside string literals, character literals and «quoted names» do not
    count; a string literal may span lines, and each of its non-blank lines is code.
    Interpolated strings are read as plain strings (an approximation)."""
    n = len(text); i = 0
    lines = nonblank = code = 0
    depth = 0; in_string = False; raw_end = None
    has_text = has_code = False              # for the current line
    while i < n:
        if depth:
            m = _IN_COMMENT.search(text, i)
            j = m.start() if m else n
            if _NONBLANK.search(text, i, j):
                has_text = True
            if not m:
                break
            tok = m.group()
            if tok == "\n":
                lines += 1; nonblank += has_text; code += has_code; has_text = has_code = False
                i = j + 1
            else:
                has_text = True
                depth += 1 if tok == "/-" else -1
                i = j + 2
            continue
        if in_string:
            if raw_end is not None:              # raw string: ends at the quote followed by its hashes
                j = text.find(raw_end, i)
                j = n if j < 0 else j
                k = text.find("\n", i, j)
                if k >= 0:
                    j = k
                if _NONBLANK.search(text, i, j):
                    has_text = has_code = True
                if j < n and text[j] == "\n":
                    lines += 1; nonblank += has_text; code += has_code; has_text = has_code = False
                    i = j + 1
                elif j < n:
                    has_text = has_code = True; in_string = False; i = j + len(raw_end); raw_end = None
                else:
                    break
                continue
            m = _IN_STRING.search(text, i)
            j = m.start() if m else n
            if _NONBLANK.search(text, i, j):
                has_text = has_code = True
            if not m:
                break
            tok = m.group()
            if tok == "\n":
                lines += 1; nonblank += has_text; code += has_code; has_text = has_code = False
                i = j + 1
            elif tok == "\\":
                has_text = has_code = True
                i = j + 1 if text[j + 1:j + 2] == "\n" else j + 2
            else:
                has_text = has_code = True; in_string = False; i = j + 1
            continue
        m = _SPECIAL.search(text, i)
        j = m.start() if m else n
        if _NONBLANK.search(text, i, j):
            has_text = has_code = True
        if not m:
            break
        tok = m.group()
        if tok == "\n":
            lines += 1; nonblank += has_text; code += has_code; has_text = has_code = False
            i = j + 1
        elif tok == "--":
            has_text = True
            k = text.find("\n", j)
            i = n if k < 0 else k
        elif tok == "/-":
            has_text = True; depth = 1; i = j + 2
        elif tok == '"':
            has_text = has_code = True; in_string = True; i = j + 1
            k = j                                 # r"..." or r#"..."# with the r not part of a name
            while k > 0 and text[k - 1] == "#":
                k -= 1
            if k > 0 and text[k - 1] == "r" and not (k > 1 and _id_rest(text[k - 2])):
                raw_end = '"' + "#" * (j - k)
        elif tok == "'":
            has_text = has_code = True
            c = None if (j > 0 and _id_rest(text[j - 1])) else _CHAR_LIT.match(text, j)
            i = c.end() if c else j + 1
        else:                                     # «quoted name»
            has_text = has_code = True
            k = text.find("»", j)
            e = text.find("\n", j)
            i = k + 1 if (k >= 0 and (e < 0 or k < e)) else j + 1
    if n and text[-1] != "\n":                     # a last line without a newline
        lines += 1; nonblank += has_text; code += has_code
    return lines, nonblank, code


# ----------------------------------------------------------------------------- the tree
class Checker:
    def __init__(self, cfg, proof_dir="proof"):
        self.dir = proof_dir                      # the directory of a board, such as "proof"
        self.board = board_of(cfg, proof_dir)     # None with --diff, which looks at all of them
        self.cfg = for_board(cfg, self.board)
        self.errors = []

    def error(self, msg):
        if len(self.errors) < MAX_ERRORS:
            self.errors.append(msg)
        elif len(self.errors) == MAX_ERRORS:
            self.errors.append("... further problems are not listed")

    def base_modules(self):
        with open(os.path.join(HERE, self.cfg["modules"]), encoding="utf-8") as f:
            return set(line.strip() for line in f if line.strip())

    def walk(self, top, local):
        """Every entry below top as (relative path, 'dir'|'file'|'other', size), without
        following symbolic links."""
        out = []; todo = [""]
        budget = 20 * self.cfg["source_limits"]["max_files"]
        while todo:
            rel = todo.pop()
            with os.scandir(os.path.join(top, rel)) as it:
                entries = sorted(it, key=lambda e: e.name)
            for e in entries:
                r = rel + "/" + e.name if rel else e.name
                if local and r == ".lake":
                    continue
                st = e.stat(follow_symlinks=False)
                if stat.S_ISDIR(st.st_mode):
                    out.append((r, "dir", 0)); todo.append(r)
                elif stat.S_ISREG(st.st_mode):
                    out.append((r, "file", st.st_size))
                else:
                    out.append((r, "other", 0))
                if len(out) > budget:
                    self.error("%s/ has more than %d entries" % (self.dir, budget))
                    return out
        return out

    def check_tree(self, repo, local=False):
        cfg = self.cfg; lim = cfg["source_limits"]; D = self.dir

        def err(msg):                             # messages name files as "proof/..."; say which directory
            self.error(msg.replace("proof/", D + "/") if D != "proof" else msg)
        proof = os.path.join(repo, D)
        stats = {"modules": 0, "lines": 0, "nonblank_lines": 0, "code_lines": 0, "bytes": 0, "max_line_chars": 0}
        if os.path.islink(proof) or not os.path.isdir(proof):
            err("proof/ is missing or is not a directory")
            return stats, {}
        owned = set(cfg["build"]["project_files"])
        modules = {}                              # module name -> relative path
        sizes = {}
        seen_owned = set(); folded = {}
        for rel, kind, size in self.walk(proof, local):
            low = rel.casefold()
            if low in folded:
                err("proof/%s and proof/%s differ only in letter case" % (show(rel), show(folded[low])))
            folded[low] = rel
            if kind == "dir":
                if not all(RE_COMPONENT.match(p) for p in rel.split("/")):
                    err("proof/%s: directory name not permitted" % show(rel))
                continue
            if kind != "file":
                err("proof/%s: not a regular file (symbolic links and special files are not permitted)" % show(rel))
                continue
            if rel in owned:
                seen_owned.add(rel)
                with open(os.path.join(HERE, cfg["project_dir"], rel), "rb") as f:
                    want = f.read()
                with open(os.path.join(proof, rel), "rb") as f:
                    got = f.read(len(want) + 1)
                if got != want:
                    err("proof/%s belongs to the judge and may not be changed" % rel)
                continue
            mod = module_of_path(rel, cfg)
            if mod is None:
                err("proof/%s: not a permitted file (see RULES.md section 3)" % show(rel))
                continue
            modules[mod] = rel; sizes[mod] = size
        for name in sorted(owned - seen_owned):
            err("proof/%s is missing" % name)
        if len(modules) > lim["max_files"]:
            err("%d Lean files; the limit is %d" % (len(modules), lim["max_files"]))
        total = sum(sizes.values())
        if total > lim["max_total_bytes"]:
            err("the Lean files have %d bytes in total; the limit is %d" % (total, lim["max_total_bytes"]))
        entry = cfg["entry_module"]
        if entry not in modules:
            err("proof/%s.lean is missing" % entry)
        if len(self.errors) >= MAX_ERRORS or len(modules) > lim["max_files"] or total > lim["max_total_bytes"]:
            return stats, modules                 # do not read an oversized tree
        base = self.base_modules()
        imports = {}
        for mod in sorted(modules):
            rel = modules[mod]
            if sizes[mod] > lim["max_file_bytes"]:
                err("proof/%s has %d bytes; the limit is %d" % (rel, sizes[mod], lim["max_file_bytes"]))
                continue
            with open(os.path.join(proof, rel), "rb") as f:
                raw = f.read(lim["max_file_bytes"] + 1)
            stats["modules"] += 1; stats["bytes"] += len(raw)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError:
                err("proof/%s is not valid UTF-8" % rel)
                continue
            if "\r" in text:
                err("proof/%s contains a carriage return (use Unix line endings)" % rel)
            if not text.endswith("\n"):
                err("proof/%s does not end with a newline" % rel)
            longest = 0; where = 0
            for k, line in enumerate(text.split("\n")):
                if len(line) > longest:
                    longest = len(line); where = k + 1
            stats["max_line_chars"] = max(stats["max_line_chars"], longest)
            if longest > lim["max_line_chars"]:
                err("proof/%s:%d: line of %d characters; the limit is %d"
                    % (rel, where, longest, lim["max_line_chars"]))
            a, b, c = count_lines(text)
            stats["lines"] += a; stats["nonblank_lines"] += b; stats["code_lines"] += c
            try:
                imports[mod] = parse_imports(text)
            except HeaderError as e:
                err("proof/%s: cannot read the import header: %s" % (rel, e))
                imports[mod] = []
            for imp in imports[mod]:
                if imp not in modules and imp not in base:
                    err("proof/%s imports %s, which is neither a module of this proof nor a module of the base"
                        % (rel, show(imp)))
        # every file must be needed: reachable from the entry module through imports
        reached = set(); todo = [entry] if entry in modules else []
        while todo:
            m = todo.pop()
            if m in reached:
                continue
            reached.add(m)
            todo.extend(i for i in imports.get(m, ()) if i in modules)
        for mod in sorted(set(modules) - reached):
            if entry in modules:
                err("proof/%s is not imported, directly or indirectly, by %s" % (modules[mod], entry))
        return stats, modules

    def check_tokens(self, repo, stats):
        """The source tokens of the proof directory (judge/flttokens.py count), as a statistic
        for every board, and the rules that its configuration names ("source_rules"): those of
        flttokens.py check, or those of lines/source_rules.py, each violation an error.  Returns
        the summary of the rules, or None if the board has none.  Nothing is counted if the tree was not read
        (it exceeded a limit), and the rules then cannot pass."""
        import flttokens as ft
        from lines import source_rules
        checks = {None: None, "flttokens": lambda files: ft.cmd_check(files, ft.rules()), "lines": source_rules.check}
        has_rules = checks[self.cfg["boards"][self.board].get("source_rules")]      # an unknown name is an error
        stats["tokens"] = None
        if not stats["modules"]:
            if has_rules:
                self.error("%s/: the rules of the board could not be checked" % self.dir)
            return {"ok": False, "counts": {}} if has_rules else None
        try:
            files = ft.files_from_dir(os.path.join(repo, self.dir))
        except (ft.SourceError, OSError) as e:
            self.error("%s/: cannot count the source tokens: %s" % (self.dir, show(str(e))))
            return {"ok": False, "counts": {}} if has_rules else None
        R = ft.rules()
        stats["tokens"] = ft.cmd_count(files, R)["total"]
        if not has_rules:
            return None
        report = has_rules(files)
        for v in report["violations"]:
            self.error("%s/%s:%d: %s: %s (rule %s of the board)"
                       % (self.dir, show(v["file"]), v["line"], show(v["word"]) if v["word"] else "-",
                          v["message"], v["rule"]))
        return {"ok": report["ok"], "counts": report["counts"]}

    def check_submission(self, repo, rel=SHARED_METADATA):
        """The metadata file of the tree: rel below repo.  Returns its contents, or None."""
        err = self.error
        path = os.path.join(repo, *rel.split("/"))
        try:
            st = os.lstat(path)
        except OSError:
            err("%s is missing%s" % (rel, "" if rel != SHARED_METADATA else
                                     " (in a working copy, name your file: --metadata submissions/LOGIN.json)"))
            return None
        if not stat.S_ISREG(st.st_mode) or st.st_size > MAX_METADATA_BYTES:
            err("%s is not a regular file of at most %d bytes" % (rel, MAX_METADATA_BYTES))
            return None
        with open(path, "rb") as f:
            return self.check_metadata(f.read(MAX_METADATA_BYTES + 1), rel)

    def check_metadata(self, raw, name):
        """The contents (bytes) of a metadata file called name.  Returns the object, or None."""
        lim = self.cfg["source_limits"]; err = self.error
        if len(raw) > MAX_METADATA_BYTES:
            err("%s is not a regular file of at most %d bytes" % (name, MAX_METADATA_BYTES))
            return None

        def no_dups(pairs):
            d = dict(pairs)
            if len(d) != len(pairs):
                raise ValueError("duplicate key")
            return d
        try:
            data = json.loads(raw.decode("utf-8"), object_pairs_hook=no_dups)
        except (ValueError, RecursionError) as e:
            err("%s is not valid JSON (%s)" % (name, show(str(e))))
            return None
        if type(data) is not dict or sorted(data) != ["models", "submitter", "summary"]:
            err("%s must have exactly the fields submitter, models and summary" % name)
            return None

        def text(value, what, limit):
            if type(value) is not str or not value:
                err("%s: %s must be a non-empty string" % (name, what))
            elif len(value) > limit:
                err("%s: %s has %d characters; the limit is %d" % (name, what, len(value), limit))
            elif clean_text(value, limit) != value:
                err("%s: %s must be plain text: no control or formatting characters, no "
                    "leading, trailing or repeated spaces" % (name, what))
        text(data["submitter"], "submitter", lim["submitter_max_chars"])
        text(data["summary"], "summary", lim["summary_max_chars"])
        if type(data["models"]) is not list or len(data["models"]) > lim["models_max"]:
            err("%s: models must be a list of at most %d strings" % (name, lim["models_max"]))
        else:
            for k, m in enumerate(data["models"]):
                text(m, "models[%d]" % k, lim["model_max_chars"])
        return data


# ----------------------------------------------------------------------------- git (plumbing only)
def git(repo, *args):
    """Run a git plumbing command that reads objects.  No hooks, filters or pagers are involved."""
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0",
           "HOME": "/nonexistent", "LC_ALL": "C"}
    p = subprocess.run(["git", "--no-pager", "-c", "core.quotePath=false", "-C", repo] + list(args),
                       capture_output=True, env=env)
    if p.returncode != 0:
        sys.stderr.write("check_source: git %s failed: %s\n" % (args[0], p.stderr.decode("utf-8", "replace")[:500]))
        sys.exit(2)
    return p.stdout


def permitted_path(path, cfg, dirs=None):
    """Is this a permitted Lean module below one of the proof directories (all of them
    unless dirs is given)?  The metadata file of a submission is found by changed_metadata."""
    for d in (dirs or proof_dirs(cfg).values()):
        if path.startswith(d + "/"):
            return module_of_path(path[len(d) + 1:], cfg) is not None
    return False


def tree_entries(repo, rev, paths):
    """(mode, type, object id, path) for every entry of a commit at or below the given paths."""
    out = []
    for item in git(repo, "ls-tree", "-r", "-z", rev, "--", *paths).split(b"\0"):
        if item:
            meta, path = item.split(b"\t", 1)
            mode, kind, oid = meta.decode().split(" ")
            out.append((mode, kind, oid, path.decode("utf-8", "surrogateescape")))
    return out


def changed_paths(repo, base, head, *paths):
    """[(status, path)] for every file in which two commits differ (below the given paths, if
    any).  A rename is listed as what it is made of: a deletion (D) and an addition (A)."""
    raw = git(repo, "diff-tree", "-r", "-z", "--no-renames", "--no-commit-id", "--name-status", base, head,
              "--", *paths)
    items = raw.split(b"\0")
    return [(items[k].decode("ascii", "replace"), items[k + 1].decode("utf-8", "surrogateescape"))
            for k in range(0, len(items) - 1, 2)]


def changed_metadata(ck, repo, head, changes, required, login=None):
    """The metadata file of a submission: the one file submissions/LOGIN.json or
    submissions/LOGIN.TAG.json that the changes [(status, path)] leading to the commit HEAD add
    or modify.  Every other change under submissions/ is reported: a name that is not permitted,
    a deletion (so also a rename), a second file, and, if login is given (see own_metadata), a
    file whose LOGIN is not that login in some letter case.  Returns the path, or None if there
    is no such file or anything was reported.
    File names are untrusted: they are checked by metadata_login and never used otherwise."""
    found = []; ok = True
    for status, path in changes:
        if not path.startswith(METADATA_DIR + "/"):
            continue
        if metadata_login(path) is None:
            ck.error("%s: not a permitted name; the metadata file of a submission is submissions/LOGIN.json or "
                     "submissions/LOGIN.TAG.json (RULES.md, section 3)" % show(path)); ok = False
        elif status == "D":
            ck.error("%s: a submission may not delete or rename a file under submissions/" % path); ok = False
        else:
            found.append(path)
    if len(found) > 1:
        ck.error("a submission adds or changes exactly one file under submissions/; this one changes %d (%s)"
                 % (len(found), ", ".join(found[:3]) + (", ..." if len(found) > 3 else ""))); ok = False
    elif not found and ok and required:
        # The record is credited to whoever the metadata file names; without one there is nobody.
        ck.error("no file under submissions/ is added or changed; " +
                 ("this pull request must add or update %s" % own_files(login) if login else
                  "a submission adds or updates submissions/YOUR-GITHUB-LOGIN.json (submitter, models, summary)"))
        ok = False
    if len(found) != 1:
        return None
    path = found[0]
    if login and metadata_login(path).lower() != login.lower():     # both are ASCII (RE_METADATA, RE_LOGIN)
        ck.error("the metadata file of this pull request must be %s (named after the GitHub login of its author), "
                 "not %s" % (own_files(login), path)); ok = False
    present = {p: (mode, kind) for mode, kind, oid, p in tree_entries(repo, head, [METADATA_DIR])}
    mode, kind = present.get(path, ("none", ""))
    if kind != "blob" or mode not in ("100644", "100755"):
        ck.error("%s: not a regular file (mode %s)" % (path, mode)); ok = False
    for other in sorted(present):
        if other != path and other.casefold() == path.casefold():
            ck.error("%s and %s differ only in letter case" % (path, show(other))); ok = False
    return path if ok else None


MOVED = "%s: no longer used; do not add or change it. Put the metadata in %s (RULES.md, section 3)"


def own_metadata(ck, repo, base, login):
    """The LOGIN of the metadata files of a pull request by the GitHub account login: login as
    the file submissions/LOGIN.json of the commit BASE spells it, if BASE has that file in other
    letter case (GitHub logins are case-insensitive), and otherwise as given.  It only makes the
    messages name the existing file; letter case is ignored when names are compared.  None, after
    reporting it, if login cannot be a LOGIN.  login comes from the API, not from the pull
    request, but is checked anyway."""
    if not RE_LOGIN.fullmatch(login):
        ck.error("the author's GitHub login %s cannot be the LOGIN of submissions/LOGIN.json, so this pull request "
                 "cannot be a submission" % show(login))
        return None
    want = "%s/%s.json" % (METADATA_DIR, login)
    for mode, kind, oid, path in tree_entries(repo, base, [METADATA_DIR]):
        if metadata_login(path) is not None and path.lower() == want.lower():
            return metadata_login(path)
    return login


def check_diff(ck, repo, base, head, login=None):
    cfg = ck.cfg
    for rev in (base, head):
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            sys.stderr.write("check_source: --diff takes two full commit ids\n"); sys.exit(2)
    own = None if login is None else own_metadata(ck, repo, base, login)
    changes = changed_paths(repo, base, head)
    changed = [path for _, path in changes]
    moved = False
    for status, path in changes:
        if path == SHARED_METADATA and status != "D":
            ck.error(MOVED % (SHARED_METADATA, own_files(own) if own else "submissions/YOUR-GITHUB-LOGIN.json"))
            moved = True
        elif not path.startswith(METADATA_DIR + "/") and not permitted_path(path, cfg):
            ck.error("%s: a submission may not touch this path" % show(path))
    dirs = proof_dirs(cfg)
    for mode, kind, oid, path in tree_entries(repo, head, sorted(dirs.values())):
        if kind != "blob" or mode not in ("100644", "100755"):
            ck.error("%s: not a regular file (mode %s)" % (show(path), mode))
    boards = sorted(b for b, d in dirs.items() if any(p.startswith(d + "/") for p in changed))
    metadata = changed_metadata(ck, repo, head, changes, required=bool(boards) and not moved, login=own)
    if login is not None and own is None:
        metadata = None                           # the login was refused, so no file can be the right one
    return sorted(changed), boards, metadata


def commit_metadata(ck, repo, rev, which):
    """(path, object id) of the metadata file of the commit REV, or None after reporting why
    there is none.  which is a full commit id (the file is the one that REV adds or modifies
    relative to that commit) or "parent" (relative to the first parent of REV)."""
    if which == "parent":
        # A commit from before submissions/ existed: its metadata is the shared file, as it
        # was when the records made from such commits were published.
        old = [e for e in tree_entries(repo, rev, [SHARED_METADATA]) if e[3] == SHARED_METADATA]
        if old:
            mode, kind, oid, path = old[0]
            if kind != "blob" or mode not in ("100644", "100755"):
                ck.error("%s: not a regular file (mode %s)" % (path, mode)); return None
            return path, oid
        parents = git(repo, "rev-list", "--parents", "-n", "1", rev).decode().split()[1:]
        if not parents:
            ck.error("commit %s has no parent in this repository, so the file under submissions/ that it "
                     "adds or changes cannot be found" % rev[:12])
            return None
        base, origin = parents[0], "its first parent"
    else:
        base, origin = which, "commit"
    path = changed_metadata(ck, repo, rev, changed_paths(repo, base, rev, METADATA_DIR), required=True)
    if path is None:
        ck.error("the metadata of commit %s is the one file under submissions/ that it adds or changes relative "
                 "to %s %s" % (rev[:12], origin, base[:12]))
        return None
    return path, [oid for mode, kind, oid, p in tree_entries(repo, rev, [path]) if p == path][0]


def extract(ck, repo, rev, dest, which="parent"):
    cfg = ck.cfg; lim = cfg["source_limits"]
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        sys.stderr.write("check_source: --extract takes a full commit id\n"); sys.exit(2)
    os.makedirs(dest)                             # must not exist yet
    owned = set(ck.dir + "/" + f for f in cfg["build"]["project_files"])
    count = 0; total = 0
    for mode, kind, oid, path in tree_entries(repo, rev, [ck.dir]):
        if kind != "blob" or mode not in ("100644", "100755"):
            ck.error("%s: not a regular file (mode %s)" % (show(path), mode)); continue
        if not (permitted_path(path, cfg, [ck.dir]) or path in owned):
            ck.error("%s: not a permitted file" % show(path)); continue
        size = int(git(repo, "cat-file", "-s", oid))
        count += 1; total += size
        if count > lim["max_files"] + 8 or size > max(lim["max_file_bytes"], 65536) or total > lim["max_total_bytes"] + 65536:
            ck.error("%s: the tree exceeds the size limits" % show(path))
            return count, None                    # nothing more is written
        target = os.path.join(dest, *path.split("/"))
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "xb") as f:
            f.write(git(repo, "cat-file", "blob", oid))
    if which == "none":
        return count, None
    # The metadata: read from its own path, checked under that name, and written under a
    # fixed one.  Its path is never used as a path to write to.
    chosen = commit_metadata(ck, repo, rev, which)
    if chosen is None:
        return count, None
    path, oid = chosen
    if int(git(repo, "cat-file", "-s", oid)) > MAX_METADATA_BYTES:
        ck.error("%s is not a regular file of at most %d bytes" % (path, MAX_METADATA_BYTES))
        return count, None
    raw = git(repo, "cat-file", "blob", oid)
    ck.check_metadata(raw, path)
    with open(os.path.join(dest, SHARED_METADATA), "xb") as f:
        f.write(raw)
    return count + 1, path


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", required=True)
    ap.add_argument("--proof-dir", help="the proof directory of a board (judge/config.json): proof, proof-axioms, "
                    "proof-tokens or proof-cost; needed except with --diff")
    ap.add_argument("--json")
    ap.add_argument("--metadata", metavar="WHICH",
                    help="the metadata file of the tree (submissions/LOGIN.json or submissions/LOGIN.TAG.json below "
                         "DIR; by default submission.json, "
                         "as --extract writes it), or with --extract where the metadata of the commit is found "
                         "(a full commit id, or parent, the default); none for no metadata")
    ap.add_argument("--metadata-name", metavar="LOGIN",
                    help="with --diff: the GitHub login of the author of the pull request; the metadata file "
                         "must then be submissions/LOGIN.json or submissions/LOGIN.TAG.json with this LOGIN, "
                         "in any letter case")
    ap.add_argument("--config")
    ap.add_argument("--local", action="store_true", help="ignore the .lake directory of the proof directory")
    ap.add_argument("--diff", nargs=2, metavar=("BASE", "HEAD"))
    ap.add_argument("--extract", nargs=2, metavar=("REV", "DEST"))
    ap.add_argument("--max-line-chars", type=int,
                    help="ORGANIZERS: another line-length limit (used once, for the unmodified baseline)")
    ap.add_argument("--max-file-bytes", type=int,
                    help="ORGANIZERS: another file-size limit (used once, for the unmodified baseline)")
    a = ap.parse_args(argv)
    cfg = load_config(a.config)
    if a.max_line_chars:
        cfg["source_limits"]["max_line_chars"] = a.max_line_chars
    if a.max_file_bytes:
        cfg["source_limits"]["max_file_bytes"] = a.max_file_bytes
    dirs = proof_dirs(cfg)
    if not a.diff and a.proof_dir not in dirs.values():
        ap.error("--proof-dir must be one of: %s" % ", ".join(dirs.values()))
    which = a.metadata
    if a.metadata_name is not None and not a.diff:
        ap.error("--metadata-name goes only with --diff")
    if a.diff:
        if which is not None:
            ap.error("--metadata does not go with --diff")
    elif a.extract:
        which = "parent" if which is None else which
        if which not in ("parent", "none") and not re.fullmatch(r"[0-9a-f]{40}", which):
            ap.error("with --extract, --metadata takes a full commit id, parent or none")
    elif which not in (None, "none") and metadata_login(which) is None:
        ap.error("--metadata takes submissions/LOGIN.json or submissions/LOGIN.TAG.json (RULES.md, section 3) "
                 "or none")
    ck = Checker(cfg, a.proof_dir or "")
    report = {"ok": False, "errors": ck.errors}
    if a.diff:
        report["mode"] = "diff"
        report["changed"], report["boards"], report["metadata"] = check_diff(ck, a.repo, a.diff[0], a.diff[1],
                                                                             a.metadata_name)
    elif a.extract:
        report["proof_dir"] = a.proof_dir
        report["mode"] = "extract"
        report["files"], report["metadata"] = extract(ck, a.repo, a.extract[0], a.extract[1], which)
    else:
        report["mode"] = "tree"
        report["proof_dir"] = a.proof_dir
        report["board"] = [b for b, d in dirs.items() if d == a.proof_dir][0]
        stats, modules = ck.check_tree(a.repo, a.local)
        rules = ck.check_tokens(a.repo, stats)
        if rules is not None:
            report["token_rules"] = rules
        report["stats"] = stats
        report["max_line_chars_limit"] = cfg["source_limits"]["max_line_chars"]
        report["submission"] = None if which == "none" else ck.check_submission(a.repo, which or SHARED_METADATA)
        report["modules"] = sorted(modules)
    report["ok"] = not ck.errors
    out = json.dumps(report, indent=1, ensure_ascii=True)
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            f.write(out + "\n")
    for e in ck.errors:
        print("error: " + e)
    if report["mode"] == "diff":
        print("changed: %d path(s); boards: %s; metadata: %s"
              % (len(report["changed"]), ", ".join(report["boards"]) or "none", report["metadata"] or "none"))
    if report["mode"] == "extract" and which != "none":
        print("metadata: %s" % (report["metadata"] or "none"))
    if report["mode"] == "tree":
        print("source: %(modules)d modules, %(lines)d lines, %(nonblank_lines)d non-blank, %(code_lines)d code, "
              "%(bytes)d bytes, longest line %(max_line_chars)d" % report["stats"]
              + ", %s tokens" % (report["stats"]["tokens"] if report["stats"]["tokens"] is not None else "no count of"))
    print("check_source: %s" % ("ok" if report["ok"] else "%d problem(s)" % len(ck.errors)))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
