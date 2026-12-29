#!/usr/bin/env python3
"""
fltscore.py -- FLTspeedrun: checks of RULES.md sections 4.1 to 4.3 and the canonical-bytes
scores of section 5, computed from an NDJSON export of lean4export or leanexport.  It is in the
format that the configuration of the base names, 3.1.0 or 3.2.0 (see Export).

  fltscore.py score EXPORT --base-table TABLE --json OUT [--max-score N] [--max-total N]
              [--new-names FILE]
  fltscore.py probe EXPORT [--json OUT]        is this an export of the theorem? (cheap)
  fltscore.py table BASE_EXPORT -o TABLE       build the base table (organizers, once)
With --board NAME before the command, everything is that of the base of this board, if it has one
of its own (judge/cfg.py): the versions in the first line of an export, the targets, the table.

Exit status of score: 0 accepted; 1 a rule is violated; 2 the file is malformed or exceeds
a limit; 3 internal error.  Anything but 0 means "not accepted".

One run reports two scores, both with the seven fields closure, expressions, levels,
declBytes, exprBytes, levelBytes, score:
  result   board "main": the new declarations (those that are not base declarations)
  total    board "axioms": every declaration the theorem depends on, base declarations
           included; only the permitted axioms and the quotient primitives are free
The checks are the same for both boards.

The export is untrusted input.  This program never runs Lean and never loads a compiled
file.  It reads the export once, line by line, and
  * accepts a line only if it is byte for byte what lean4export prints for its content,
    so there is exactly one way to read it (no duplicate keys, spacing, number or
    string spellings on which two parsers could disagree);
  * requires indices to be consecutive and every reference to point backwards, so the
    expression graph is acyclic by construction and nothing here recurses;
  * requires every constant to be declared before the first declaration that could use
    it (members of one inductive block may refer to each other);
  * uses byte strings or bounded integers as keys of every hash table.  CPython hashes
    byte strings with a keyed hash (SipHash) seeded at start-up, so an input cannot be
    built to make the tables degenerate; the program refuses to run without that;
  * stops at a wall-clock limit, a CPU limit and an address-space limit.

Standard library only (CPython 3.11 or later).  See judge/README.md for the definitions.
"""
import argparse, hashlib, json, os, re, resource, signal, struct, sys, time
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from cfg import for_board

VERSION = "1.0"
sha256 = hashlib.sha256

# ----------------------------------------------------------------------------- tags
BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ, NAT, STR, BYTES = range(11)
L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM = range(5)
MAX_INT = (1 << 31) - 1               # every index, count and de Bruijn index
QUOT_KIND = {"type": b"\x00", "ctor": b"\x01", "lift": b"\x02", "ind": b"\x03"}
SAFETY = {"safe": b"\x00", "unsafe": b"\x01", "partial": b"\x02"}

DEFAULT_LIMITS = {                    # overridden by "limits.scorer" of config.json
    "max_line_bytes": 16 << 20, "max_names": 20_000_000, "max_levels": 20_000_000,
    "max_expressions": 150_000_000, "max_declarations": 5_000_000, "max_nat_digits": 100_000,
    "max_universe_params": 64, "max_memory_mb": 12_000,
}
MAX_PARAM_SETS = 1_000_000            # distinct sets of universe parameters in one export
MAX_PROBLEMS = 50                     # rule violations listed in a report


class Malformed(Exception):
    """The file is not a well-formed export, or it exceeds a limit (exit status 2)."""


# ----------------------------------------------------------------------------- the line grammar
# These patterns ARE the accepted syntax of name, level and expression lines: exactly the
# bytes Lean's Json.compress produces (keys sorted, no spaces, numbers without leading
# zeros).  Declaration lines and string tokens go through json.loads and must then equal
# their re-serialisation by lean_compress below.
_N = rb"(0|[1-9][0-9]*)"
_BI = rb'"(?:default|implicit|strictImplicit|instImplicit)"'


def _rx(pattern):
    return re.compile(pattern + rb"\n").fullmatch


RE_APP = _rx(rb'\{"app":\{"arg":' + _N + rb',"fn":' + _N + rb'\},"ie":' + _N + rb'\}')
RE_BVAR = _rx(rb'\{"bvar":' + _N + rb',"ie":' + _N + rb'\}')
RE_CONST = _rx(rb'\{"const":\{"name":' + _N + rb',"us":\[((?:(?:0|[1-9][0-9]*)(?:,(?:0|[1-9][0-9]*))*)?)\]\},"ie":' + _N + rb'\}')
RE_PI = _rx(rb'\{"forallE":\{"binderInfo":' + _BI + rb',"body":' + _N + rb',"name":' + _N + rb',"type":' + _N + rb'\},"ie":' + _N + rb'\}')
RE_LAM = _rx(rb'\{"ie":' + _N + rb',"lam":\{"binderInfo":' + _BI + rb',"body":' + _N + rb',"name":' + _N + rb',"type":' + _N + rb'\}\}')
RE_LET = _rx(rb'\{"ie":' + _N + rb',"letE":\{"body":' + _N + rb',"name":' + _N + rb',"nondep":false,"type":' + _N + rb',"value":' + _N + rb'\}\}')
RE_PROJ = _rx(rb'\{"ie":' + _N + rb',"proj":\{"idx":' + _N + rb',"struct":' + _N + rb',"typeName":' + _N + rb'\}\}')
RE_SORT = _rx(rb'\{"ie":' + _N + rb',"sort":' + _N + rb'\}')
RE_NAT = _rx(rb'\{"ie":' + _N + rb',"natVal":"' + _N + rb'"\}')
RE_BYTES = _rx(rb'\{"byteArrayVal":"((?:[0-9a-f]{2})*)","ie":' + _N + rb'\}')
RE_STR = _rx(rb'\{"ie":' + _N + rb',"strVal":(".*")\}')
RE_LSUCC = _rx(rb'\{"il":' + _N + rb',"succ":' + _N + rb'\}')
RE_LMAX = _rx(rb'\{"il":' + _N + rb',"(i?max)":\[' + _N + rb',' + _N + rb'\]\}')
RE_LPARAM = _rx(rb'\{"il":' + _N + rb',"param":' + _N + rb'\}')
RE_NSTR = _rx(rb'\{"in":' + _N + rb',"str":\{"pre":' + _N + rb',"str":(".*")\}\}')
RE_NNUM = _rx(rb'\{"in":' + _N + rb',"num":\{"i":' + _N + rb',"pre":' + _N + rb'\}\}')

_LEAN_ESC = re.compile(r'["\\\x00-\x1f]')
_LEAN_ESC_MAP = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r"}


def lean_string(s):
    """A string as Lean's Json.renderString writes it."""
    return '"' + _LEAN_ESC.sub(lambda m: _LEAN_ESC_MAP.get(m.group()) or "\\u%04x" % ord(m.group()), s) + '"'


def lean_compress(o):
    """A JSON value as Lean's Json.compress writes it."""
    t = type(o)
    if t is dict:
        return "{" + ",".join(lean_string(k) + ":" + lean_compress(o[k]) for k in sorted(o)) + "}"
    if t is list:
        return "[" + ",".join(lean_compress(x) for x in o) + "]"
    if t is str:
        return lean_string(o)
    if t is bool:
        return "true" if o else "false"
    if t is int:
        return str(o)
    raise Malformed("unsupported JSON value")


def _no_float(s):
    raise Malformed("non-integer number")


_decode = json.JSONDecoder(parse_float=_no_float, parse_constant=_no_float).decode


def string_token(token):
    """Decode a JSON string token (bytes); it must be in Lean's canonical spelling."""
    text = token.decode("utf-8")
    s = _decode(text)
    if type(s) is not str or lean_string(s) != text:
        raise Malformed("string not in canonical form")
    return s


# ----------------------------------------------------------------------------- names
_PLAIN = re.compile(r"[^\x00-\x20\x7f.«»\\]+")
_CTRL = re.compile(r"[\x00-\x1f\x7f]")


def component_str(c):
    """Injective rendering of one name component.  A component that is empty, all digits,
    or contains a dot, guillemets, a backslash, a space or a control character is quoted."""
    if _PLAIN.fullmatch(c) and not (c.isascii() and c.isdigit()):
        return c
    c = c.replace("\\", "\\\\").replace("»", "\\»")
    return "«" + _CTRL.sub(lambda m: "\\x%02x" % ord(m.group()), c) + "»"


class Decl:
    """One constant.  kind: axiom | def | thm | opaque | quot | ind | ctor | rec."""
    __slots__ = ("kind", "name", "lparams", "type", "value", "unsafe", "hash", "all", "ctors",
                 "induct", "line")

    def __init__(self, kind, name, lparams, type_, value=None, unsafe=False, all_=(), ctors=(),
                 induct=None, line=0):
        self.kind = kind; self.name = name; self.lparams = lparams; self.type = type_
        self.value = value; self.unsafe = unsafe; self.hash = None
        self.all = all_; self.ctors = ctors; self.induct = induct; self.line = line


def _u32(x):
    return x.to_bytes(4, "big")


# ----------------------------------------------------------------------------- parser
class Export:
    """One export file, validated and held in flat arrays."""

    def __init__(self, limits, forbidden=(), format="3.1.0"):
        self.L = limits
        # The format of the base in use (config.json, "export": "format"), never the file's own claim.
        # 3.2.0 has byte array literals, and other flags in the record of an inductive type.
        if format not in ("3.1.0", "3.2.0"):
            raise ValueError("unknown export format %s" % format)
        self.v32 = format == "3.2.0"
        self.forbidden = frozenset(forbidden)
        self.meta = None
        self.names = ["[anonymous]"]              # name index -> rendering (injective)
        self.nhash = [sha256(b"N\x00").digest()]
        self.ltag = bytearray([L_ZERO]); self.la = array("i", [0]); self.lb = array("i", [0])
        self.lps = array("i", [0])                # level -> id of its set of universe parameters
        self.lhash = [sha256(b"L\x00").digest()]
        self.etag = bytearray(); self.ea = array("i"); self.eb = array("i"); self.ec = array("i")
        self.eps = array("i")                     # expression -> id of its set of universe parameters
        self.eloose = array("i")                  # expression -> number of loose bound variables
        self.ehash = bytearray()                  # 32 bytes per expression (Merkle hash)
        self.uslists = [()]                       # distinct universe-level lists of const nodes
        self.lits = []                            # payload of literals: decimal digits, or UTF-8 text
        self.psets = [()]                         # id -> sorted tuple of universe-parameter names
        self._pset_id = {b"": 0}
        self._union = {}
        self.decls = {}                           # name index -> Decl
        self.order = []                           # Decls in file order
        self.forbidden_used = set()               # names of forbidden constants that occur
        self.blocks = 0
        self.lines = 0; self.bytes = 0; self.sha256 = None

    # sets of universe parameters, interned; the key is a byte string
    def pset(self, names):
        key = array("i", names).tobytes()
        i = self._pset_id.get(key)
        if i is None:
            if len(names) > self.L["max_universe_params"]:
                raise Malformed("an expression mentions more than %d universe parameters"
                                % self.L["max_universe_params"])
            if len(self.psets) >= MAX_PARAM_SETS:
                raise Malformed("too many distinct sets of universe parameters")
            i = self._pset_id[key] = len(self.psets)
            self.psets.append(names)
        return i

    def union(self, x, y):
        """Union of two non-empty, different parameter sets.  The key is an integer below
        2**40 (ids are below MAX_PARAM_SETS), so distinct keys have distinct hashes."""
        k = (x << 20 | y) if x < y else (y << 20 | x)
        r = self._union.get(k)
        if r is None:
            r = self._union[k] = self.pset(tuple(sorted(set(self.psets[x]) | set(self.psets[y]))))
        return r

    def load(self, path, progress=None):
        L = self.L
        max_line = L["max_line_bytes"]; max_digits = L["max_nat_digits"]
        max_names = L["max_names"]; max_levels = L["max_levels"]; max_exprs = L["max_expressions"]
        names = self.names; nhash = self.nhash; seen_names = set(nhash)
        ltag = self.ltag; la = self.la; lb = self.lb; lps = self.lps; lhash = self.lhash
        etag = self.etag; ea = self.ea; eb = self.eb; ec = self.ec; eps = self.eps
        eloose = self.eloose; ehash = self.ehash; lits = self.lits; uslists = self.uslists
        us_id = {b"": 0}; us_ps = [0]; us_hash = [b""]
        union = self.union; forbidden = self.forbidden; forbidden_idx = set()
        declared = self.decls
        pending = set()        # constants named by expression lines but not declared yet
        nn = 1; nl = 1; ne = 0; lineno = 0; nbytes = 0
        digest = sha256(); t0 = time.time()
        with open(path, "rb") as f:
            line = f.readline(max_line + 1)
            lineno = 1; nbytes = len(line); digest.update(line)
            try:
                o = _decode(line.decode("utf-8"))
                if type(o) is not dict or list(o) != ["meta"] or lean_compress(o) + "\n" != line.decode("utf-8"):
                    raise Malformed("not a meta line in canonical form")
                self.meta = o["meta"]
            except (KeyError, TypeError, ValueError, RecursionError, Malformed) as e:
                raise Malformed("line 1: bad meta line (%s)" % (e,)) from None
            while True:
                line = f.readline(max_line + 1)
                if not line:
                    break
                lineno += 1; nbytes += len(line); digest.update(line)
                try:
                    if line[-1] != 10:
                        raise Malformed("line longer than %d bytes, or no final newline" % max_line)
                    if ne > max_exprs:
                        raise Malformed("more than %d expressions" % max_exprs)
                    p = line[:6]
                    if p == b'{"app"':
                        m = RE_APP(line)
                        a = int(m[1]); f_ = int(m[2])
                        if int(m[3]) != ne or a >= ne or f_ >= ne:
                            raise Malformed("bad index")
                        etag.append(APP); ea.append(f_); eb.append(a); ec.append(0)
                        x = eps[f_]; y = eps[a]
                        eps.append(x if (x == y or y == 0) else (y if x == 0 else union(x, y)))
                        x = eloose[f_]; y = eloose[a]
                        eloose.append(x if x > y else y)
                        ehash += sha256(b"E\x03" + ehash[32*f_:32*f_+32] + ehash[32*a:32*a+32]).digest()
                        ne += 1
                    elif p == b'{"ie":':
                        m = RE_LAM(line)
                        if m:
                            b = int(m[2]); n = int(m[3]); t = int(m[4])
                            if int(m[1]) != ne or b >= ne or t >= ne or n >= nn:
                                raise Malformed("bad index")
                            etag.append(LAM); ea.append(t); eb.append(b); ec.append(0)
                            x = eps[t]; y = eps[b]
                            eps.append(x if (x == y or y == 0) else (y if x == 0 else union(x, y)))
                            x = eloose[t]; y = eloose[b] - 1
                            eloose.append(x if x > y else y)
                            # binder names and binder info are not hashed: see README
                            ehash += sha256(b"E\x04" + ehash[32*t:32*t+32] + ehash[32*b:32*b+32]).digest()
                            ne += 1
                            continue
                        m = RE_LET(line)
                        if m:
                            b = int(m[2]); n = int(m[3]); t = int(m[4]); v = int(m[5])
                            if int(m[1]) != ne or b >= ne or t >= ne or v >= ne or n >= nn:
                                raise Malformed("bad index")
                            etag.append(LET); ea.append(t); eb.append(v); ec.append(b)
                            x = eps[t]
                            for y in (eps[v], eps[b]):
                                x = x if (x == y or y == 0) else (y if x == 0 else union(x, y))
                            eps.append(x)
                            eloose.append(max(eloose[t], eloose[v], eloose[b] - 1))
                            ehash += sha256(b"E\x06" + ehash[32*t:32*t+32] + ehash[32*v:32*v+32]
                                            + ehash[32*b:32*b+32]).digest()
                            ne += 1
                            continue
                        m = RE_PROJ(line)
                        if m:
                            i = int(m[2]); x = int(m[3]); n = int(m[4])
                            if int(m[1]) != ne or x >= ne or not (1 <= n < nn) or i > MAX_INT:
                                raise Malformed("bad index")
                            etag.append(PROJ); ea.append(n); eb.append(x); ec.append(i)
                            eps.append(eps[x]); eloose.append(eloose[x])
                            if n not in declared:
                                pending.add(n)
                            if n in forbidden_idx:
                                self.forbidden_used.add(names[n])
                            ehash += sha256(b"E\x07" + nhash[n] + ehash[32*x:32*x+32] + b"%d" % i).digest()
                            ne += 1
                            continue
                        m = RE_SORT(line)
                        if m:
                            u = int(m[2])
                            if int(m[1]) != ne or u >= nl:
                                raise Malformed("bad index")
                            etag.append(SORT); ea.append(u); eb.append(0); ec.append(0)
                            eps.append(lps[u]); eloose.append(0)
                            ehash += sha256(b"E\x01" + lhash[u]).digest()
                            ne += 1
                            continue
                        m = RE_NAT(line)
                        if m:
                            s = m[2]
                            if int(m[1]) != ne or len(s) > max_digits:
                                raise Malformed("bad natural-number literal (limit: %d digits)" % max_digits)
                            etag.append(NAT); ea.append(len(lits)); eb.append(0); ec.append(0)
                            eps.append(0); eloose.append(0); lits.append(s)
                            ehash += sha256(b"E\x08" + s).digest()
                            ne += 1
                            continue
                        m = RE_STR(line)
                        if m:
                            if int(m[1]) != ne:
                                raise Malformed("bad index")
                            s = string_token(m[2]).encode("utf-8")      # refuses lone surrogates
                            etag.append(STR); ea.append(len(lits)); eb.append(0); ec.append(0)
                            eps.append(0); eloose.append(0); lits.append(s)
                            ehash += sha256(b"E\x09" + s).digest()
                            ne += 1
                            continue
                        raise Malformed("not an expression line in canonical form")
                    elif p == b'{"fora':
                        m = RE_PI(line)
                        b = int(m[1]); n = int(m[2]); t = int(m[3])
                        if int(m[4]) != ne or b >= ne or t >= ne or n >= nn:
                            raise Malformed("bad index")
                        etag.append(PI); ea.append(t); eb.append(b); ec.append(0)
                        x = eps[t]; y = eps[b]
                        eps.append(x if (x == y or y == 0) else (y if x == 0 else union(x, y)))
                        x = eloose[t]; y = eloose[b] - 1
                        eloose.append(x if x > y else y)
                        ehash += sha256(b"E\x05" + ehash[32*t:32*t+32] + ehash[32*b:32*b+32]).digest()
                        ne += 1
                    elif p == b'{"cons':
                        m = RE_CONST(line)
                        n = int(m[1]); key = m[2]
                        if int(m[3]) != ne or not (1 <= n < nn):
                            raise Malformed("bad index")
                        uid = us_id.get(key)
                        if uid is None:                    # a new list of universe levels
                            us = tuple(int(u) for u in key.split(b","))
                            x = 0
                            for u in us:
                                if u >= nl:
                                    raise Malformed("bad index")
                                y = lps[u]
                                x = x if (x == y or y == 0) else (y if x == 0 else union(x, y))
                            uid = us_id[key] = len(uslists)
                            uslists.append(us); us_ps.append(x)
                            us_hash.append(b"".join([lhash[u] for u in us]))
                        etag.append(CONST); ea.append(n); eb.append(uid); ec.append(0)
                        eps.append(us_ps[uid]); eloose.append(0)
                        if n not in declared:
                            pending.add(n)
                        if n in forbidden_idx:
                            self.forbidden_used.add(names[n])
                        ehash += sha256(b"E\x02" + nhash[n] + us_hash[uid]).digest()
                        ne += 1
                    elif p == b'{"bvar':
                        m = RE_BVAR(line)
                        i = int(m[1])
                        if int(m[2]) != ne or i >= MAX_INT:
                            raise Malformed("bad index")
                        etag.append(BVAR); ea.append(i); eb.append(0); ec.append(0)
                        eps.append(0); eloose.append(i + 1)
                        ehash += sha256(b"E\x00" + b"%d" % i).digest()
                        ne += 1
                    elif p == b'{"byte' and self.v32:
                        m = RE_BYTES(line)
                        if int(m[2]) != ne:
                            raise Malformed("bad index")
                        s = bytes.fromhex(m[1].decode("ascii"))
                        etag.append(BYTES); ea.append(len(lits)); eb.append(0); ec.append(0)
                        eps.append(0); eloose.append(0); lits.append(s)
                        ehash += sha256(b"E\x0a" + s).digest()
                        ne += 1
                    elif p == b'{"in":':
                        m = RE_NSTR(line)
                        if m:
                            pre = int(m[2])
                            if int(m[1]) != nn or pre >= nn:
                                raise Malformed("bad index")
                            c = string_token(m[3])
                            h = sha256(b"N\x01" + nhash[pre] + c.encode("utf-8")).digest()
                            c = component_str(c)
                        else:
                            m = RE_NNUM(line)
                            pre = int(m[3])
                            if int(m[1]) != nn or pre >= nn or len(m[2]) > 20:
                                raise Malformed("bad index")
                            h = sha256(b"N\x02" + nhash[pre] + m[2]).digest()
                            c = m[2].decode("ascii")
                        if h in seen_names:
                            raise Malformed("the same name occurs twice")
                        seen_names.add(h)
                        s = (names[pre] + "." + c) if pre else c
                        if s in forbidden:
                            forbidden_idx.add(nn)
                        names.append(s); nhash.append(h)
                        nn += 1
                        if nn > max_names:
                            raise Malformed("more than %d names" % max_names)
                    elif p == b'{"il":':
                        m = RE_LSUCC(line)
                        if m:
                            a = int(m[2])
                            if int(m[1]) != nl or a >= nl:
                                raise Malformed("bad index")
                            ltag.append(L_SUCC); la.append(a); lb.append(0); lps.append(lps[a])
                            lhash.append(sha256(b"L\x01" + lhash[a]).digest())
                        else:
                            m = RE_LMAX(line)
                            if m:
                                a = int(m[3]); b = int(m[4])
                                if int(m[1]) != nl or a >= nl or b >= nl:
                                    raise Malformed("bad index")
                                x = lps[a]; y = lps[b]
                                lps.append(x if (x == y or y == 0) else (y if x == 0 else union(x, y)))
                                if m[2] == b"max":
                                    ltag.append(L_MAX); h = b"L\x02"
                                else:
                                    ltag.append(L_IMAX); h = b"L\x03"
                                la.append(a); lb.append(b)
                                lhash.append(sha256(h + lhash[a] + lhash[b]).digest())
                            else:
                                m = RE_LPARAM(line)
                                n = int(m[2])
                                if int(m[1]) != nl or not (1 <= n < nn):
                                    raise Malformed("bad index")
                                ltag.append(L_PARAM); la.append(n); lb.append(0)
                                lps.append(self.pset((n,)))
                                lhash.append(sha256(b"L\x04" + nhash[n]).digest())
                        nl += 1
                        if nl > max_levels:
                            raise Malformed("more than %d universe levels" % max_levels)
                    else:
                        text = line.decode("utf-8")
                        o = _decode(text)
                        if type(o) is not dict or lean_compress(o) + "\n" != text:
                            raise Malformed("not in canonical form")
                        new = self._declaration(o, nn, ne, lineno, forbidden_idx)
                        if pending:
                            # Only the members of an inductive block may be named before their own line.
                            if declared[new[0]].kind == "ind":
                                pending.difference_update(new)
                            if pending:
                                raise Malformed("constant %s is used before it is declared"
                                                % names[min(pending)])
                        if progress and len(self.order) % 50000 < len(new):
                            progress("  %d declarations, %d expressions, %.0f s"
                                     % (len(self.order), ne, time.time() - t0))
                except Malformed as e:
                    raise Malformed("line %d: %s" % (lineno, e)) from None
                except (KeyError, TypeError, ValueError, RecursionError, AttributeError, IndexError,
                        OverflowError) as e:
                    # A regular expression that did not match gives TypeError (None is not
                    # subscriptable); json and int raise ValueError; all mean a malformed line.
                    raise Malformed("line %d: malformed (%s)" % (lineno, type(e).__name__)) from None
        if pending:
            raise Malformed("constant %s is used but never declared" % names[min(pending)])
        self.lines = lineno; self.bytes = nbytes; self.sha256 = digest.hexdigest()
        return self

    # ------------------------------------------------------------------ declaration lines
    def _declaration(self, o, nn, ne, lineno, forbidden_idx):
        """Validate one declaration line, register its constants, return their name indices."""
        if len(o) != 1:
            raise Malformed("unexpected keys")
        (kind, d), = o.items()
        nhash = self.nhash; ehash = self.ehash; eps = self.eps; eloose = self.eloose
        psets = self.psets; max_params = self.L["max_universe_params"]

        def keys(d, *ks):
            if type(d) is not dict or len(d) != len(ks):
                raise Malformed("bad %s record" % kind)
            return [d[k] for k in ks]

        def name(x):
            if type(x) is not int or not (1 <= x < nn):
                raise Malformed("bad name reference")
            return x

        def namelist(xs):
            if type(xs) is not list:
                raise Malformed("bad name list")
            return tuple(name(x) for x in xs)

        def lparams(xs):
            ps = namelist(xs)
            if len(set(ps)) != len(ps) or len(ps) > max_params:
                raise Malformed("bad universe parameters (repeated, or more than %d)" % max_params)
            return ps

        def expr(x, ps):
            """A closed expression whose universe parameters are among ps."""
            if type(x) is not int or not (0 <= x < ne):
                raise Malformed("bad expression reference")
            if eloose[x]:
                raise Malformed("loose bound variable")
            if eps[x] and not set(psets[eps[x]]) <= set(ps):
                raise Malformed("universe parameter that the declaration does not bind")
            return x

        def nat(x):
            if type(x) is not int or not (0 <= x <= MAX_INT):
                raise Malformed("bad count")
            return x

        def boolean(x):
            if type(x) is not bool:
                raise Malformed("bad boolean")
            return x

        def eh(x):
            return bytes(ehash[32*x:32*x+32])

        def hnames(ns):
            return _u32(len(ns)) + b"".join([nhash[n] for n in ns])

        def flag(b):
            return b"\x01" if b else b"\x00"

        new = []
        if kind == "thm":
            al, lp, n, t, v = keys(d, "all", "levelParams", "name", "type", "value")
            ps = lparams(lp)
            c = Decl("thm", name(n), ps, expr(t, ps), expr(v, ps), all_=namelist(al), line=lineno)
            c.hash = sha256(b"D\x02" + nhash[c.name] + hnames(ps) + eh(c.type) + eh(c.value)
                            + hnames(c.all)).digest()
            new.append(c)
        elif kind == "def":
            al, hints, lp, n, safety, t, v = keys(d, "all", "hints", "levelParams", "name", "safety",
                                                  "type", "value")
            if hints == "opaque":
                hb = b"\x00"
            elif hints == "abbrev":
                hb = b"\x01"
            else:
                (r,) = keys(hints, "regular")
                if type(r) is not int or not (0 <= r < (1 << 32)):
                    raise Malformed("bad reducibility hint")
                hb = b"\x02" + _u32(r)
            if type(safety) is not str:
                raise Malformed("bad safety")
            sb = SAFETY[safety]
            ps = lparams(lp)
            c = Decl("def", name(n), ps, expr(t, ps), expr(v, ps), unsafe=(safety != "safe"),
                     all_=namelist(al), line=lineno)
            c.hash = sha256(b"D\x01" + nhash[c.name] + hnames(ps) + eh(c.type) + eh(c.value) + hb + sb
                            + hnames(c.all)).digest()
            new.append(c)
        elif kind == "opaque":
            al, un, lp, n, t, v = keys(d, "all", "isUnsafe", "levelParams", "name", "type", "value")
            ps = lparams(lp)
            c = Decl("opaque", name(n), ps, expr(t, ps), expr(v, ps), unsafe=boolean(un),
                     all_=namelist(al), line=lineno)
            c.hash = sha256(b"D\x03" + nhash[c.name] + hnames(ps) + eh(c.type) + eh(c.value)
                            + flag(c.unsafe) + hnames(c.all)).digest()
            new.append(c)
        elif kind == "axiom":
            un, lp, n, t = keys(d, "isUnsafe", "levelParams", "name", "type")
            ps = lparams(lp)
            c = Decl("axiom", name(n), ps, expr(t, ps), unsafe=boolean(un), line=lineno)
            c.hash = sha256(b"D\x00" + nhash[c.name] + hnames(ps) + eh(c.type) + flag(c.unsafe)).digest()
            new.append(c)
        elif kind == "quot":
            k, lp, n, t = keys(d, "kind", "levelParams", "name", "type")
            if type(k) is not str:
                raise Malformed("bad quot kind")
            ps = lparams(lp)
            c = Decl("quot", name(n), ps, expr(t, ps), line=lineno)
            c.hash = sha256(b"D\x04" + nhash[c.name] + hnames(ps) + eh(c.type) + QUOT_KIND[k]).digest()
            new.append(c)
        elif kind == "inductive":
            ctors, recs, types = keys(d, "ctors", "recs", "types")
            if type(types) is not list or type(ctors) is not list or type(recs) is not list or not types:
                raise Malformed("bad inductive block")
            parts = [b"D\x05", _u32(len(types)), _u32(len(ctors)), _u32(len(recs))]
            for x in types:
                shape = (("hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK") if self.v32
                         else ("isReflexive",))
                (al, cs, un, isrec, lp, n, nidx, nnest, npar, t, *fl) = keys(
                    x, "all", "ctors", "isUnsafe", "isRec", "levelParams", "name",
                    "numIndices", "numNested", "numParams", "type", *shape)
                ps = lparams(lp)
                c = Decl("ind", name(n), ps, expr(t, ps), unsafe=boolean(un), all_=namelist(al),
                         ctors=namelist(cs), line=lineno)
                parts.append(sha256(b"I\x00" + nhash[c.name] + hnames(ps) + eh(c.type) + _u32(nat(npar))
                                    + _u32(nat(nidx)) + hnames(c.all) + hnames(c.ctors) + _u32(nat(nnest))
                                    + flag(boolean(isrec)) + b"".join([flag(boolean(z)) for z in fl]) + flag(c.unsafe)).digest())
                new.append(c)
            tnames = tuple(c.name for c in new)
            owner = {}
            for c in new:
                if c.all != tnames:
                    raise Malformed("inductive block: 'all' differs from the block's types")
                for k in c.ctors:
                    if k in owner:
                        raise Malformed("inductive block: constructor listed twice")
                    owner[k] = c.name
            for x in ctors:
                (cidx, ind, un, lp, n, nf, npar, t) = keys(
                    x, "cidx", "induct", "isUnsafe", "levelParams", "name", "numFields", "numParams", "type")
                ps = lparams(lp)
                c = Decl("ctor", name(n), ps, expr(t, ps), unsafe=boolean(un), induct=name(ind), line=lineno)
                if owner.get(c.name) != c.induct:
                    raise Malformed("inductive block: constructor not listed by its inductive type")
                parts.append(sha256(b"I\x01" + nhash[c.name] + hnames(ps) + eh(c.type) + nhash[c.induct]
                                    + _u32(nat(cidx)) + _u32(nat(npar)) + _u32(nat(nf)) + flag(c.unsafe)).digest())
                new.append(c)
            if tuple(c.name for c in new[len(types):]) != tuple(k for t_ in new[:len(types)] for k in t_.ctors):
                raise Malformed("inductive block: constructor list does not match the types")
            for x in recs:
                (al, un, k, lp, n, nidx, nmin, nmot, npar, rules, t) = keys(
                    x, "all", "isUnsafe", "k", "levelParams", "name", "numIndices", "numMinors",
                    "numMotives", "numParams", "rules", "type")
                ps = lparams(lp)
                c = Decl("rec", name(n), ps, expr(t, ps), unsafe=boolean(un), all_=namelist(al), line=lineno)
                if not set(c.all) <= set(tnames):
                    raise Malformed("inductive block: recursor names a type outside the block")
                if type(rules) is not list:
                    raise Malformed("bad recursor rules")
                rp = [b"I\x02", nhash[c.name], hnames(ps), eh(c.type), hnames(c.all), _u32(nat(npar)),
                      _u32(nat(nidx)), _u32(nat(nmot)), _u32(nat(nmin)), flag(boolean(k)), flag(c.unsafe),
                      _u32(len(rules))]
                for r in rules:
                    rc, rn, rr = keys(r, "ctor", "nfields", "rhs")
                    rp.append(nhash[name(rc)] + _u32(nat(rn)) + eh(expr(rr, ps)))
                parts.append(sha256(b"".join(rp)).digest())
                new.append(c)
            h = sha256(b"".join(parts)).digest()
            for c in new:                         # every member carries the hash of the whole block
                c.hash = h
            self.blocks += 1
        else:
            raise Malformed("unknown record %r" % (kind[:40],))
        out = []
        for c in new:
            if c.name in self.decls or c.name in out:
                raise Malformed("constant %s is declared twice" % self.names[c.name])
            if c.name in forbidden_idx:
                self.forbidden_used.add(self.names[c.name])
            out.append(c.name)
        if len(self.order) + len(new) > self.L["max_declarations"]:
            raise Malformed("more than %d declarations" % self.L["max_declarations"])
        for c in new:
            self.decls[c.name] = c
            self.order.append(c)
        return out


# ----------------------------------------------------------------------------- base table
TABLE_MAGIC = "# fltspeedrun-base-table 1 sha256"


def write_table(ex, path):
    rows = sorted((ex.names[c.name], c.kind, c.hash.hex()) for c in ex.order)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(TABLE_MAGIC + "\n")
        f.write("# meta " + json.dumps(ex.meta, sort_keys=True) + "\n")
        f.write("# entries %d\n" % len(rows))
        for n, k, h in rows:
            f.write("%s\t%s\t%s\n" % (h, k, n))
    return len(rows)


def read_table(path):
    """Returns ({name: kind + TAB + hex hash}, meta, sha256 of the file)."""
    with open(path, "rb") as f:
        raw = f.read()
    digest = sha256(raw).hexdigest()
    lines = raw.decode("utf-8").split("\n")
    if lines[0] != TABLE_MAGIC or not lines[1].startswith("# meta ") or not lines[2].startswith("# entries ") \
            or lines[-1] != "":
        raise Malformed("not a base table: %s" % path)
    meta = json.loads(lines[1][7:])
    table = {}
    for line in lines[3:-1]:
        h, k, n = line.split("\t")
        table[n] = k + "\t" + h
    if len(table) != int(lines[2][10:]) or len(table) != len(lines) - 4:
        raise Malformed("base table: wrong number of entries")
    return table, meta, digest


# ----------------------------------------------------------------------------- scoring (RULES.md section 5)
LEVEL_COST = {L_ZERO: 1, L_SUCC: 5, L_PARAM: 5, L_MAX: 9, L_IMAX: 9}
DECL_COST = {"thm": 13, "opaque": 13, "def": 18, "ctor": 4}
P_BI = struct.Struct("<BI").pack
P_BII = struct.Struct("<BII").pack
P_BIII = struct.Struct("<BIII").pack


class OverCap(Exception):
    pass


class Scorer:
    """Canonical bytes of a set of declarations.

    A canonical node is identified by a byte string: its tag and the ids of its children,
    with a universe parameter replaced by its position in the owning declaration.  An
    export expression without universe parameters has one canonical node (gmemo).  One
    with parameters has one for each way its own parameters are numbered (pmemo, keyed by
    that numbering), so nothing is traversed again for a declaration that merely has other
    parameters besides.  Work is linear in the export plus the number of distinct nodes.

    The node tables persist between calls of add, so the declarations of the main board
    can be added first and the rest of the dependency closure afterwards: the counters
    then hold the main score and, later, the total."""

    def __init__(self, ex):
        self.ex = ex
        self.levels = {}; self.exprs = {}        # canonical key -> id
        self.level_bytes = 0; self.expr_bytes = 0; self.decl_bytes = 0
        self.gmemo = array("i", [-1]) * len(ex.etag)
        self.pmemo = {}                          # numbering id << 32 | expression -> canonical id
        self.glevel = {}; self.plevel = {}       # the same for universe levels
        self.numberings = {}                     # positions as bytes -> numbering id

    def closure(self, root, new):
        """The declarations of new (name index -> Decl) reachable from the root, in order
        of discovery.  Declarations outside new are leaves: nothing below them is followed."""
        ex = self.ex; etag = ex.etag; ea = ex.ea; eb = ex.eb; ec = ex.ec
        visited = bytearray(len(etag))
        work = [root]; seen = set(); order = []
        while work:
            x = work.pop()
            if x in seen:
                continue
            seen.add(x)
            c = new[x]
            order.append(c)
            if c.kind == "rec":                  # a recursor brings its block and is otherwise free
                work.extend(c.all)
                continue
            # Constants of the type and the value, including structure names of projections.
            # The marks are global: an expression scanned for an earlier declaration has had
            # its constants followed then.
            stack = [c.type] if c.value is None else [c.type, c.value]
            while stack:
                e = stack.pop()
                if visited[e]:
                    continue
                visited[e] = 1
                t = etag[e]
                if t == APP or t == LAM or t == PI:
                    stack.append(ea[e]); stack.append(eb[e])
                elif t == CONST:
                    if ea[e] in new:
                        work.append(ea[e])
                elif t == LET:
                    stack.append(ea[e]); stack.append(eb[e]); stack.append(ec[e])
                elif t == PROJ:
                    if ea[e] in new:
                        work.append(ea[e])
                    stack.append(eb[e])
            if c.kind == "ind":
                work.extend(c.all); work.extend(c.ctors)
            elif c.kind == "ctor":
                work.append(c.induct)
        return order

    def _numbering(self, ps, pos, ctx):
        """Id of the way the parameter set ps is numbered in the current declaration."""
        r = ctx.get(ps)
        if r is None:
            key = array("i", [pos[n] for n in self.ex.psets[ps]]).tobytes()
            r = self.numberings.get(key)
            if r is None:
                r = self.numberings[key] = len(self.numberings)
            ctx[ps] = r
        return r

    def _level(self, u, pos, ctx):
        ex = self.ex; ltag = ex.ltag; la = ex.la; lb = ex.lb; lps = ex.lps
        levels = self.levels; glevel = self.glevel; plevel = self.plevel

        def get(v):
            ps = lps[v]
            if ps == 0:
                return glevel.get(v, -1)
            return plevel.get(self._numbering(ps, pos, ctx) << 32 | v, -1)

        stack = [u]
        while stack:
            v = stack[-1]
            if get(v) >= 0:
                stack.pop(); continue
            t = ltag[v]
            if t == L_ZERO:
                key = b"\x00"
            elif t == L_PARAM:
                key = P_BI(L_PARAM, pos[la[v]])
            elif t == L_SUCC:
                a = get(la[v])
                if a < 0:
                    stack.append(la[v]); continue
                key = P_BI(L_SUCC, a)
            else:
                a = get(la[v]); b = get(lb[v])
                if a < 0 or b < 0:
                    if a < 0: stack.append(la[v])
                    if b < 0: stack.append(lb[v])
                    continue
                key = P_BII(t, a, b)
            i = levels.get(key)
            if i is None:
                i = levels[key] = len(levels)
                self.level_bytes += LEVEL_COST[t]
            ps = lps[v]
            if ps == 0:
                glevel[v] = i
            else:
                plevel[self._numbering(ps, pos, ctx) << 32 | v] = i
            stack.pop()
        return get(u)

    def _expr(self, root, pos, ctx):
        ex = self.ex; etag = ex.etag; ea = ex.ea; eb = ex.eb; ec = ex.ec; eps = ex.eps
        gmemo = self.gmemo; pmemo = self.pmemo; exprs = self.exprs; lits = ex.lits
        numbering = self._numbering
        cost_sum = 0
        stack = [root]
        while stack:
            e = stack[-1]
            ps = eps[e]
            slot = (numbering(ps, pos, ctx) << 32 | e) if ps else -1
            if (pmemo.get(slot, -1) if ps else gmemo[e]) >= 0:
                stack.pop(); continue
            t = etag[e]
            if t == APP or t == LAM or t == PI:
                a = ea[e]; b = eb[e]
                x = eps[a]; ca = pmemo.get(numbering(x, pos, ctx) << 32 | a, -1) if x else gmemo[a]
                x = eps[b]; cb = pmemo.get(numbering(x, pos, ctx) << 32 | b, -1) if x else gmemo[b]
                if ca < 0 or cb < 0:
                    if ca < 0: stack.append(a)
                    if cb < 0: stack.append(b)
                    continue
                key = P_BII(t, ca, cb); cost = 9
            elif t == CONST:
                us = ex.uslists[eb[e]]
                cl = [self._level(u, pos, ctx) for u in us]
                key = struct.pack("<BI%dI" % len(cl), CONST, ea[e], *cl)
                cost = 9 + 4 * len(cl)
            elif t == BVAR:
                key = P_BI(BVAR, ea[e]); cost = 5
            elif t == SORT:
                key = P_BI(SORT, self._level(ea[e], pos, ctx)); cost = 5
            elif t == LET:
                kids = (ea[e], eb[e], ec[e]); ids = []
                for a in kids:
                    x = eps[a]
                    ids.append(pmemo.get(numbering(x, pos, ctx) << 32 | a, -1) if x else gmemo[a])
                if min(ids) < 0:
                    stack.extend(a for a, i in zip(kids, ids) if i < 0)
                    continue
                key = P_BIII(LET, ids[0], ids[1], ids[2]); cost = 13
            elif t == PROJ:
                a = eb[e]
                x = eps[a]; ca = pmemo.get(numbering(x, pos, ctx) << 32 | a, -1) if x else gmemo[a]
                if ca < 0:
                    stack.append(a); continue
                key = P_BIII(PROJ, ea[e], ec[e], ca); cost = 13
            elif t == NAT:
                digits = lits[ea[e]]
                key = b"\x08" + digits               # canonical decimal: one spelling per number
                cost = 5 + (max(int(digits).bit_length(), 1) + 7) // 8
            elif t == BYTES:
                key = b"\x0a" + lits[ea[e]]
                cost = 5 + len(lits[ea[e]])
            else:                                    # STR
                key = b"\x09" + lits[ea[e]]
                cost = 5 + len(lits[ea[e]])
            i = exprs.get(key)
            if i is None:
                i = exprs[key] = len(exprs)
                cost_sum += cost
            if ps:
                pmemo[slot] = i
            else:
                gmemo[e] = i
            stack.pop()
        self.expr_bytes += cost_sum

    def add(self, decls, cap=0):
        """Charge the given declarations (each once).  cap: stop above this many bytes."""
        for c in decls:
            if c.kind != "rec":
                pos = {n: i for i, n in enumerate(c.lparams)}; ctx = {}
                self._expr(c.type, pos, ctx)
                if c.kind == "ind":
                    self.decl_bytes += 8 + (13 if c.all[0] == c.name else 0)
                else:
                    self.decl_bytes += DECL_COST[c.kind]
                    if c.value is not None:
                        self._expr(c.value, pos, ctx)
            if cap and self.level_bytes + self.expr_bytes + self.decl_bytes > cap:
                raise OverCap()

    def fields(self, closure):
        """The seven result fields for what has been added so far."""
        return {"closure": closure, "expressions": len(self.exprs), "levels": len(self.levels),
                "declBytes": self.decl_bytes, "exprBytes": self.expr_bytes, "levelBytes": self.level_bytes,
                "score": self.level_bytes + self.expr_bytes + self.decl_bytes}


# ----------------------------------------------------------------------------- judging (RULES.md 4.1 to 4.3)
def judge(ex, table, cfg, max_score=0, max_total=0):
    """Returns the report fields that depend on the rules.  problems lists rule violations."""
    names = ex.names
    problems = []

    def problem(msg):
        if len(problems) < MAX_PROBLEMS:
            problems.append(msg)
        elif len(problems) == MAX_PROBLEMS:
            problems.append("... further problems are not listed")

    # Base or new.  A declaration is a base declaration if the table has its name with the
    # same kind and hash.  The hash covers the declaration and names every constant it uses;
    # those were declared earlier in the file, so by induction along the file a matching
    # hash means the whole cone below the declaration is the base's.
    new = {}; n_base = 0
    for c in ex.order:
        ent = table.get(names[c.name])
        if ent is None:
            new[c.name] = c
        elif ent == c.kind + "\t" + c.hash.hex():
            n_base += 1
        else:
            problem("%s has the name of a base declaration but differs from it" % names[c.name])
            new[c.name] = c
    del ex.ehash[:]                               # the hashes are not needed any more

    # 4.2 Kinds of new declarations.
    for c in new.values():
        n = names[c.name]
        if c.kind == "axiom":
            problem("new axiom %s" % n)
        elif c.kind == "quot":
            problem("new quotient declaration %s" % n)
        elif c.unsafe:
            problem("unsafe or partial declaration %s" % n)
    # 4.3 Axioms: the file may contain the permitted axioms of the base and no other axiom.
    axioms = []
    for c in ex.order:
        if c.kind == "axiom":
            n = names[c.name]
            axioms.append(n)
            if n not in cfg["allowed_axioms"]:
                problem("axiom %s is not permitted" % n)
    for n in sorted(ex.forbidden_used):
        problem("forbidden constant %s occurs in the export" % n)

    # 4.1 The statement.
    by_name = {names[i]: i for i in ex.decls}
    root = by_name.get(cfg["theorem"]); st = by_name.get(cfg["statement"])
    info = {"name": cfg["theorem"], "declared": root is not None}
    result = None; total = None; order = []; order_all = []
    if root is None:
        problem("the export does not declare %s" % cfg["theorem"])
    else:
        c = ex.decls[root]
        t = c.type
        ok = (c.kind == "thm" and not c.lparams and ex.etag[t] == CONST and st is not None
              and ex.ea[t] == st and ex.uslists[ex.eb[t]] == ())
        info.update(kind=c.kind, universeParams=len(c.lparams), typeIsStatement=ok,
                    statementIsBase=st is not None and st not in new, new=root in new)
        if not ok:
            problem("%s is not a theorem without universe parameters whose type is the constant %s"
                    % (cfg["theorem"], cfg["statement"]))
        if not info["statementIsBase"]:
            problem("%s is not the base declaration" % cfg["statement"])
        if root not in new:
            problem("%s is a base declaration" % cfg["theorem"])
        elif any(c.kind in ("axiom", "quot") for c in new.values()):
            pass                                  # no score is defined: these kinds have no cost
        else:
            sc = Scorer(ex)
            try:
                # Board "main": the new declarations reachable from the theorem.
                order = sc.closure(root, new)
                sc.add(order, max_score)
                result = sc.fields(len(order))
            except OverCap:
                problem("the score exceeds %d canonical bytes; it was not computed further" % max_score)
            if result is not None:
                # Board "axioms": everything reachable from the theorem, base declarations
                # included.  Only axioms and quotient primitives are free; 4.2 and 4.3 make
                # sure that these are the three permitted axioms and Quot, Quot.mk,
                # Quot.lift, Quot.ind of the base.  The nodes of the main board are already
                # in the tables, so only the remaining declarations are added.
                everything = {c.name: c for c in ex.order if c.kind not in ("axiom", "quot")}
                try:
                    order_all = sc.closure(root, everything)
                    main = set(c.name for c in order)
                    sc.add([c for c in order_all if c.name not in main], max_total)
                    total = sc.fields(len(order_all))
                except OverCap:
                    problem("the total exceeds %d canonical bytes; it was not computed further" % max_total)
    # lean4export writes only what the requested constants need.  A new declaration that the
    # theorem does not need is padding for the kernels (recursors come with their block).
    if result is not None:
        reached = set(c.name for c in order)
        stray = [names[c.name] for c in new.values()
                 if c.name not in reached and not (c.kind == "rec" and set(c.all) <= reached)]
        if stray:
            problem("%d new declarations are not needed by %s (for example %s)"
                    % (len(stray), cfg["theorem"], ", ".join(sorted(stray)[:3])))

    def kinds(ds):
        out = {}
        for c in ds:
            out[c.kind] = out.get(c.kind, 0) + 1
        return dict(sorted(out.items()))

    return {"problems": problems, "root": info, "result": result, "total": total, "axioms": axioms,
            "new": [(c.kind, names[c.name]) for c in new.values()],
            "constants": {"base": n_base, "new": len(new), "newByKind": kinds(new.values()),
                          "closureByKind": kinds(order), "totalClosureByKind": kinds(order_all)}}


# ----------------------------------------------------------------------------- guards
class Limit(Exception):
    pass


def install_guards(seconds, memory_mb):
    """Fail closed on resource exhaustion, whatever the input does."""
    if not sys.flags.hash_randomization:
        sys.exit("fltscore: Python hash randomization is off (PYTHONHASHSEED=0?); refusing to run")
    if memory_mb:
        resource.setrlimit(resource.RLIMIT_AS, (memory_mb << 20, memory_mb << 20))
    if seconds:
        def on_alarm(signum, frame):
            raise Limit("time limit of %d s exceeded" % seconds)
        signal.signal(signal.SIGALRM, on_alarm)
        signal.setitimer(signal.ITIMER_REAL, seconds)
        # backstop in case the interpreter cannot deliver the signal: the kernel kills us
        resource.setrlimit(resource.RLIMIT_CPU, (int(seconds) + 60, int(seconds) + 90))


def load_config(path, board=None):
    with open(path, "rb") as f:
        raw = f.read()
    cfg = json.loads(raw.decode("utf-8"))
    cfg["_sha256"] = sha256(raw).hexdigest()
    if board is not None and board not in cfg["boards"]:
        raise Malformed("--board must be one of: %s" % ", ".join(cfg["boards"]))
    return for_board(cfg, board)


def peak_rss_mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


def expected_meta(cfg):
    return {"exporter": {"name": "lean4export", "version": cfg["export"]["format"]},
            "format": {"version": cfg["export"]["format"]},
            "lean": {"githash": cfg["build"]["lean_githash"], "version": cfg["build"]["lean_version"]}}


# ----------------------------------------------------------------------------- commands
def cmd_score(a, cfg, log):
    t0 = time.time()
    limits = dict(DEFAULT_LIMITS); limits.update(cfg["limits"].get("scorer", {}))
    install_guards(a.seconds if a.seconds is not None else cfg["limits"]["score_seconds"],
                   limits["max_memory_mb"])
    if a.root:
        cfg["theorem"] = a.root
    report = {"tool": {"name": "fltscore", "version": VERSION, "config_sha256": cfg["_sha256"]},
              "accepted": False, "status": "malformed", "problems": [], "result": None, "total": None}
    code = 2
    try:
        try:
            table, tmeta, tsha = read_table(a.base_table)
            pinned = cfg["base_table"]["sha256"]
            report["baseTable"] = {"sha256": tsha, "entries": len(table), "pinned": tsha == pinned}
            if tsha != pinned and not a.unpinned_table:
                raise Malformed("the base table is not the published one (sha256 %s, expected %s)"
                                % (tsha, pinned))
            size = os.path.getsize(a.export)
            if size > cfg["export"]["max_bytes"]:
                raise Malformed("the export is %d bytes; the limit is %d" % (size, cfg["export"]["max_bytes"]))
            t1 = time.time()
            ex = Export(limits, cfg["forbidden_constants"], cfg["export"]["format"]).load(a.export, progress=log)
            t2 = time.time()
            report["export"] = {"sha256": ex.sha256, "bytes": ex.bytes, "lines": ex.lines,
                                "names": len(ex.names), "levels": len(ex.ltag), "expressions": len(ex.etag),
                                "declarations": len(ex.order), "inductiveBlocks": ex.blocks, "meta": ex.meta}
            if ex.meta != tmeta or (not a.unpinned_table and ex.meta != expected_meta(cfg)):
                raise Malformed("the export was not made by the pinned Lean and lean4export (meta %s)"
                                % json.dumps(ex.meta, sort_keys=True)[:300])
            r = judge(ex, table, cfg, a.max_score or 0, a.max_total or 0)
            t3 = time.time()
            report.update(problems=r["problems"], root=r["root"], result=r["result"], total=r["total"],
                          axioms=r["axioms"], constants=r["constants"])
            report["cost"] = {"tableSeconds": round(t1 - t0, 1), "parseSeconds": round(t2 - t1, 1),
                              "scoreSeconds": round(t3 - t2, 1)}
            if a.new_names:
                with open(a.new_names, "w", encoding="utf-8") as f:
                    json.dump(r["new"], f)
            if r["problems"]:
                report["status"] = "rejected"; code = 1
            else:
                report["status"] = "accepted"; report["accepted"] = True; code = 0
        except Malformed as e:
            report["problems"] = ["malformed export: %s" % e]
        except Limit as e:
            report["problems"] = ["limit: %s" % e]
        except MemoryError:
            ex = table = None
            report["problems"] = ["limit: more than %d MB of memory needed" % limits["max_memory_mb"]]
    except Limit as e:                            # the alarm can also go off inside a handler above
        report["problems"] = ["limit: %s" % e]
    signal.setitimer(signal.ITIMER_REAL, 0)
    report.setdefault("cost", {}).update(seconds=round(time.time() - t0, 1), peakRssMB=peak_rss_mb())
    out = json.dumps(report, indent=1, ensure_ascii=True)
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            f.write(out + "\n")
    if not a.quiet:
        print(out)
    return code


RE_THM_NAME = re.compile(rb'"name":(\d+),')


def cmd_probe(a, cfg, log):
    """A cheap look at an export: its hash and size, and whether it declares the theorem."""
    want = ('{"pre":0,"str":%s}}\n' % lean_string(cfg["theorem"])).encode("utf-8")
    digest = sha256(); nbytes = lines = 0; idx = None; found = False; meta = None
    max_bytes = cfg["export"]["max_bytes"]; problem = None
    with open(a.export, "rb") as f:
        for line in f:
            lines += 1; nbytes += len(line); digest.update(line)
            if nbytes > max_bytes:
                problem = "the export is larger than %d bytes" % max_bytes
                break
            if lines == 1:
                try:
                    meta = json.loads(line.decode("utf-8")).get("meta")
                except (ValueError, AttributeError):
                    meta = None
            elif idx is None:
                if line.endswith(want) and line.startswith(b'{"in":'):
                    idx = int(line[6:line.index(b",")])
            elif not found and line.startswith(b'{"thm":'):
                m = RE_THM_NAME.search(line)
                found = bool(m) and int(m[1]) == idx
    if problem is None and meta != expected_meta(cfg):
        problem = "the first line is not the meta line of the pinned Lean and lean4export"
    if problem is None and not found:
        problem = "the export does not contain a theorem named %s" % cfg["theorem"]
    report = {"ok": problem is None, "problem": problem, "sha256": digest.hexdigest(), "bytes": nbytes,
              "lines": lines, "meta": meta, "theorem": cfg["theorem"], "theoremFound": found}
    out = json.dumps(report, indent=1, ensure_ascii=True)
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            f.write(out + "\n")
    if not a.quiet:
        print(out)
    return 0 if problem is None else 2


def cmd_table(a, cfg, log):
    t0 = time.time()
    install_guards(0, 0)
    limits = dict(DEFAULT_LIMITS)
    limits.update(max_names=1 << 30, max_levels=1 << 30, max_expressions=MAX_INT, max_declarations=1 << 30)
    ex = Export(limits, format=cfg["export"]["format"]).load(a.export, progress=log)
    bad = [ex.names[c.name] for c in ex.order if c.unsafe]
    if bad:
        raise Malformed("the base export contains unsafe or partial declarations, e.g. %s" % bad[0])
    n = write_table(ex, a.output)
    with open(a.output, "rb") as f:
        tsha = hashlib.file_digest(f, "sha256").hexdigest()
    kinds = {}
    for c in ex.order:
        kinds[c.kind] = kinds.get(c.kind, 0) + 1
    print(json.dumps({"entries": n, "sha256": tsha, "bytes": os.path.getsize(a.output),
                      "kinds": dict(sorted(kinds.items())), "meta": ex.meta,
                      "export": {"sha256": ex.sha256, "bytes": ex.bytes, "lines": ex.lines,
                                 "names": len(ex.names), "levels": len(ex.ltag), "expressions": len(ex.etag)},
                      "seconds": round(time.time() - t0, 1), "peakRssMB": peak_rss_mb()}, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", default=os.path.join(HERE, "config.json"))
    ap.add_argument("--board", metavar="NAME", help="the board, for the base that it names")
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("score", help="check and score an export")
    s.add_argument("export")
    s.add_argument("--base-table", required=True)
    s.add_argument("--json", help="write the report here")
    s.add_argument("--max-score", type=int, default=0, help="stop once the score (board main) exceeds this")
    s.add_argument("--max-total", type=int, default=0, help="stop once the total (board axioms) exceeds this")
    s.add_argument("--seconds", type=float, help="time limit (default: limits.score_seconds)")
    s.add_argument("--new-names", metavar="FILE", help="write the kinds and names of the declarations that are not in the base here")
    s.add_argument("--root", help="TESTING: another theorem name")
    s.add_argument("--unpinned-table", action="store_true",
                   help="TESTING: accept a base table other than the published one")
    s.add_argument("-q", "--quiet", action="store_true")
    p = sub.add_parser("probe", help="hash an export and look for the theorem")
    p.add_argument("export"); p.add_argument("--json"); p.add_argument("-q", "--quiet", action="store_true")
    t = sub.add_parser("table", help="build the base table from an export of the whole base")
    t.add_argument("export"); t.add_argument("-o", "--output", required=True)
    t.add_argument("-q", "--quiet", action="store_true")
    a = ap.parse_args(argv)
    sys.set_int_max_str_digits(DEFAULT_LIMITS["max_nat_digits"] + 100)
    log = (lambda m: None) if a.quiet else (lambda m: print(m, file=sys.stderr, flush=True))
    try:
        cfg = load_config(a.config, a.board)
        return {"score": cmd_score, "probe": cmd_probe, "table": cmd_table}[a.cmd](a, cfg, log)
    except Malformed as e:
        print("fltscore: %s" % e, file=sys.stderr)
        return 2
    except Exception as e:                        # a bug in this program: fail closed, visibly
        print("fltscore: internal error: %s: %s" % (type(e).__name__, e), file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
