#!/usr/bin/env python3
"""Tests for fltscore.py on small hand-built exports.  No Lean is needed.

  python3 -I judge/tests/test_fltscore.py

Part 1: the scoring rules.  Part 2: what the base hash covers.  Part 3: malformed and
dishonest exports, each of which must be refused for the expected reason.  Part 4: the
input shapes that made the reference scorer slow (hash collisions, deep chains, shared
terms): they must be handled in linear time.  Part 5: the limits.  All of it is done for
each of the export formats, 3.1.0 (the format of config.json, which is what a test that
imports this file gets) and 3.2.0.  Part 6: what is new in 3.2.0.
"""
import json, os, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import fltscore as fs

CONFIG = os.path.join(JUDGE, "config.json")
CFG = fs.load_config(CONFIG)
FORMATS = ("3.1.0", "3.2.0"); FORMAT = CFG["export"]["format"]
META = {"meta": fs.expected_meta(CFG)}
THM = CFG["theorem"]; STMT = CFG["statement"]


def use_format(format):
    """From here on the exports have this format, and so has the configuration of the scorer."""
    global CONFIG, CFG, FORMAT, META
    cfg = json.load(open(os.path.join(JUDGE, "config.json"), encoding="utf-8")); cfg["export"]["format"] = format
    CONFIG = write("config-%s.json" % format, json.dumps(cfg))
    CFG = fs.load_config(CONFIG); FORMAT = format; META = {"meta": fs.expected_meta(CFG)}


def flags(k=False):
    """The flags of an inductive type that depend on the format."""
    return ({"isReflexive": k} if FORMAT == "3.1.0" else
            {"hasEta": k, "hasLargeElim": False, "hasProjections": k, "isImpredicative": False, "isK": k})


class Builder:
    """Writes export lines the way lean4export does (sequential indices, canonical bytes)."""

    def __init__(self):
        self.out = [fs.lean_compress(META)]; self.names = {}; self.nn = 1; self.nl = 1; self.ne = 0
        self.seen = {}                      # like lean4export, never emit the same level or expression twice

    def emit(self, o):
        self.out.append(fs.lean_compress(o))

    def raw(self, line):
        self.out.append(line)

    def name(self, dotted):
        pre = 0; path = ()
        for c in dotted.split("."):
            c = int(c) if c.isdigit() else c
            path += (c,)
            if path not in self.names:
                self.emit({"in": self.nn, "str": {"pre": pre, "str": c}} if isinstance(c, str)
                          else {"in": self.nn, "num": {"pre": pre, "i": c}})
                self.names[path] = self.nn; self.nn += 1
            pre = self.names[path]
        return pre

    def level(self, key, val):
        k = ("l", key, fs.lean_compress(val))
        if k not in self.seen:
            self.emit({"il": self.nl, key: val}); self.seen[k] = self.nl; self.nl += 1
        return self.seen[k]

    def param(self, n):
        n = self.name(n); return self.level("param", n)

    def expr(self, key, val):
        k = ("e", key, fs.lean_compress(val))
        if k not in self.seen:
            self.emit({"ie": self.ne, key: val}); self.seen[k] = self.ne; self.ne += 1
        return self.seen[k]

    def const(self, n, us=()):
        n = self.name(n); return self.expr("const", {"name": n, "us": list(us)})

    def app(self, f, a): return self.expr("app", {"fn": f, "arg": a})
    def bvar(self, i): return self.expr("bvar", i)
    def sort(self, u): return self.expr("sort", u)
    def nat(self, n): return self.expr("natVal", str(n))
    def string(self, s): return self.expr("strVal", s)
    def bytearray(self, s): return self.expr("byteArrayVal", s.hex())

    def binder(self, kind, n, t, b, bi="default"):
        n = self.name(n); return self.expr(kind, {"name": n, "type": t, "body": b, "binderInfo": bi})

    def lam(self, n, t, b, bi="default"): return self.binder("lam", n, t, b, bi)
    def pi(self, n, t, b, bi="default"): return self.binder("forallE", n, t, b, bi)

    def let(self, n, t, v, b):
        return self.expr("letE", {"name": self.name(n), "type": t, "value": v, "body": b, "nondep": False})

    def proj(self, s, i, x):
        return self.expr("proj", {"typeName": self.name(s), "idx": i, "struct": x})

    def thm(self, n, t, v, lps=()):
        n = self.name(n); lps = [self.name(p) for p in lps]
        self.emit({"thm": {"all": [n], "levelParams": lps, "name": n, "type": t, "value": v}})

    def defn(self, n, t, v, lps=(), safety="safe", hints="abbrev"):
        n = self.name(n); lps = [self.name(p) for p in lps]
        self.emit({"def": {"all": [n], "hints": hints, "levelParams": lps, "name": n, "safety": safety,
                           "type": t, "value": v}})

    def axiom(self, n, t):
        n = self.name(n)
        self.emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": n, "type": t}})

    def opaque(self, n, t, v, unsafe=False):
        n = self.name(n)
        self.emit({"opaque": {"all": [n], "isUnsafe": unsafe, "levelParams": [], "name": n, "type": t, "value": v}})

    def quot(self, n, t, kind, lps=()):
        n = self.name(n); lps = [self.name(p) for p in lps]
        self.emit({"quot": {"kind": kind, "levelParams": lps, "name": n, "type": t}})

    def structure(self, n, ty, ctor_type, rec_type, unsafe=False):
        """A one-constructor inductive n with constructor n.mk and recursor n.rec.  (The
        scorer does not type-check, so the constructor and recursor types are placeholders.)"""
        i = self.name(n); k = self.name(n + ".mk"); r = self.name(n + ".rec")
        self.emit({"inductive": {
            "types": [{"all": [i], "ctors": [k], "isRec": False, **flags(), "isUnsafe": unsafe,
                       "levelParams": [], "name": i, "numIndices": 0, "numNested": 0, "numParams": 0, "type": ty}],
            "ctors": [{"cidx": 0, "induct": i, "isUnsafe": unsafe, "levelParams": [], "name": k, "numFields": 0,
                       "numParams": 0, "type": ctor_type}],
            "recs": [{"all": [i], "isUnsafe": unsafe, "k": False, "levelParams": [], "name": r, "numIndices": 0,
                      "numMinors": 1, "numMotives": 1, "numParams": 0,
                      "rules": [{"ctor": k, "nfields": 0, "rhs": rec_type}], "type": rec_type}]}})

    def text(self):
        return "\n".join(self.out) + "\n"


def base(b):
    """A toy base: True, the statement := True, the three axioms, Nat, String, and the
    forbidden constant Lean.reduceBool (it exists in the real base too)."""
    prop = b.sort(0)
    t = b.const("True")                      # named before its block line: allowed for block members only
    b.structure("True", prop, t, t)
    b.defn(STMT, prop, t)
    for a in CFG["allowed_axioms"]:
        b.axiom(a, t)
    one = b.level("succ", 0); typ = b.sort(one)
    n = b.const("Nat"); b.structure("Nat", typ, n, n)
    s = b.const("String"); b.structure("String", typ, s, s)
    return {"prop": prop, "True": t, "Nat": n, "String": s, "Type": typ, "intro": b.const("True.mk")}


TMP = tempfile.mkdtemp(prefix="fltscore-test-")
FAILED = []; COUNT = [0]


def write(name, text):
    p = os.path.join(TMP, name)
    with open(p, "wb") as f:
        f.write(text if isinstance(text, bytes) else text.encode("utf-8"))
    return p


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:400] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


def score(text, table, *opts, config=None):
    """Run the scorer as the judge does (a separate isolated interpreter).  Returns
    (exit status, report, seconds)."""
    path = write("x.ndjson", text); out = os.path.join(TMP, "x.json")
    if os.path.exists(out):
        os.remove(out)
    cmd = [sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--config", config or CONFIG]
    cmd += ["score", path, "--base-table", table, "--unpinned-table", "--json", out, "-q"] + list(opts)
    t = time.time()
    p = subprocess.run(cmd, capture_output=True)
    dt = time.time() - t
    report = json.load(open(out)) if os.path.exists(out) else {"problems": [p.stderr.decode()]}
    return p.returncode, report, dt


def refused(name, text, table, needle, code, *opts, config=None):
    rc, r, _ = score(text, table, *opts, config=config)
    msgs = r.get("problems", [])
    check(name, rc == code and any(needle in m for m in msgs) and not r.get("accepted"),
          "wanted exit %d and %r, got exit %d and %r" % (code, needle, rc, msgs[:3]))


def hash_coverage():
    """Change every field of every kind of record, one at a time, and check that the Merkle
    hash of that record changes, except for the fields that are ignored on purpose (binder
    names and binder info).  A mutation may instead be refused by the parser."""
    b = Builder()
    u = b.param("u"); v = b.param("v"); s1 = b.level("succ", u); mx = b.level("max", [s1, v]); im = b.level("imax", [v, s1])
    p = b.sort(0); su = b.sort(u); smx = b.sort(mx); sim = b.sort(im)
    for n in "ABC":                                    # every constant must be declared before use
        b.axiom(n, p)
    cS = b.const("S"); b.structure("S", p, cS, cS)
    A = b.const("A", [u, v]); B = b.const("B", [s1]); C = b.const("C")
    ap = b.app(A, B); ap2 = b.app(B, C)
    lam = b.lam("x", su, ap, "implicit"); pi = b.pi("y", smx, ap2, "instImplicit")
    let = b.let("z", sim, lam, pi)
    proj = b.proj("S", 1, let)
    n7 = b.nat(7); st = b.string("abc")
    if FORMAT == "3.2.0":
        b.defn("bytes", p, b.bytearray(b"\x01\xff"))
    b.axiom("ax", C)
    b.defn("d1", lam, let, lps=("u", "v"), hints={"regular": 5})
    b.defn("d2", p, proj, lps=("u", "v"), hints="abbrev")
    b.thm("t1", ap, ap2, lps=("u", "v"))
    b.opaque("o1", n7, st)
    b.quot("Quot", su, "type", lps=("u",)); b.quot("Quot.mk", sim, "ctor", lps=("u", "v"))
    I = b.name("I"); J = b.name("J"); Ic = b.name("I.c"); Jc = b.name("J.c"); Jd = b.name("J.d")
    Ir = b.name("I.rec"); Jr = b.name("J.rec")
    lp = [b.name("u"), b.name("v")]
    ty = lambda n, cs, t: {"all": [I, J], "ctors": cs, "isRec": True, **flags(), "isUnsafe": False,
                           "levelParams": lp, "name": n, "numIndices": 1, "numNested": 0, "numParams": 2, "type": t}
    ct = lambda n, ind, i, t: {"cidx": i, "induct": ind, "isUnsafe": False, "levelParams": lp, "name": n,
                               "numFields": 3, "numParams": 2, "type": t}
    rc = lambda n, t, rules: {"all": [I, J], "isUnsafe": False, "k": False, "levelParams": lp, "name": n,
                              "numIndices": 1, "numMinors": 3, "numMotives": 2, "numParams": 2, "rules": rules, "type": t}
    b.emit({"inductive": {"types": [ty(I, [Ic], su), ty(J, [Jc, Jd], smx)],
                          "ctors": [ct(Ic, I, 0, ap), ct(Jc, J, 0, ap2), ct(Jd, J, 1, lam)],
                          "recs": [rc(Ir, pi, [{"ctor": Ic, "nfields": 3, "rhs": let}]),
                                   rc(Jr, proj, [{"ctor": Jc, "nfields": 3, "rhs": n7}, {"ctor": Jd, "nfields": 3, "rhs": st}])]}})
    lines = b.out[:]
    IGNORED = {("lam", "name"), ("forallE", "name"), ("letE", "name"), ("lam", "binderInfo"), ("forallE", "binderInfo")}
    ENUMS = {"default": "implicit", "implicit": "default", "instImplicit": "default", "strictImplicit": "default",
             "abbrev": "opaque", "opaque": "abbrev", "safe": "partial", "type": "ind", "ctor": "lift"}
    limits = dict(fs.DEFAULT_LIMITS)

    def load(ls):
        return fs.Export(limits, format=FORMAT).load(write("h.ndjson", "\n".join(ls) + "\n"))

    def digest(ex, o, lineno):
        if "ie" in o: return bytes(ex.ehash[32 * o["ie"]:32 * o["ie"] + 32])
        if "in" in o: return ex.nhash[o["in"]]
        if "il" in o: return ex.lhash[o["il"]]
        return [c.hash for c in ex.order if c.line == lineno]

    def leaves(o, path=()):
        if isinstance(o, dict):
            for k2 in o: yield from leaves(o[k2], path + (k2,))
        elif isinstance(o, list):
            for i2 in range(len(o)): yield from leaves(o[i2], path + (i2,))
            yield path, ("append",)
            if o: yield path, ("drop",)
        else:
            yield path, o

    def variants(o, path, leaf):
        def put(val):
            c = json.loads(json.dumps(o)); x = c
            for k2 in path[:-1]: x = x[k2]
            x[path[-1]] = val
            return c
        cur = o
        for k2 in path: cur = cur[k2]
        if leaf == ("append",): return [put(cur + [cur[0] if cur else 1])]
        if leaf == ("drop",): return [put(cur[:-1])]
        if isinstance(leaf, bool): return [put(not leaf)]
        if isinstance(leaf, int): return [put(leaf + 1)] + ([put(leaf - 1)] if leaf > 0 else [])
        if path[-1] == "natVal": return [put(str(int(leaf) + 1))]
        if path[-1] == "byteArrayVal": return [put(leaf[:-1] + "0"), put(leaf[2:]), put(leaf + "00"), put(leaf[1:])]
        return [put(ENUMS.get(leaf, leaf + "x"))]

    ex0 = load(lines)
    covered = refusals = ignored_ok = 0; bad = []
    for i in range(1, len(lines)):
        o = json.loads(lines[i])
        h0 = digest(ex0, o, i + 1)
        for path, leaf in leaves(o):
            if path in (("ie",), ("in",), ("il",)):
                continue                                   # the record's own index: any change breaks the sequence
            for m in variants(o, path, leaf):
                try:
                    ex = load(lines[:i] + [fs.lean_compress(m)] + lines[i + 1:])
                except fs.Malformed:
                    refusals += 1; continue
                same = digest(ex, m, i + 1) == h0
                if len(path) >= 2 and (path[0], path[-1]) in IGNORED:
                    ignored_ok += same
                    if not same: bad.append("ignored field changed the hash: line %d %s" % (i + 1, path))
                elif same:
                    bad.append("hash blind to line %d %s" % (i + 1, path))
                else:
                    covered += 1
    check("hash coverage: %d field changes alter the hash, %d are refused, %d ignored on purpose"
          % (covered, refusals, ignored_ok), not bad and covered > 150 and ignored_ok >= 5, "; ".join(bad[:5]))


def new_in_320(table, submission):
    """Part 6: byte array literals and the flags of inductive types, and that neither format is taken for the other."""
    def with_bytes(s):
        b, k = submission()
        b.defn("d", k["True"], b.bytearray(s)); b.thm(THM, b.const(STMT), b.const("d"))
        return b

    cost = lambda s: score(with_bytes(s).text(), table)[1]["result"]["score"]
    check("byte array payload: one byte costs 1, whatever its value", cost(b"\x00") - cost(b"") == 1
          and cost(b"\xff" * 9) - cost(b"\x00") == 8)
    b, k = submission(); b.defn("d", k["True"], b.string("ab")); b.thm(THM, b.const(STMT), b.const("d"))
    check("a byte array costs like a string of as many bytes", score(b.text(), table)[1]["result"]["score"] == cost(b"ab"))
    b, k = submission()
    b.defn("d", k["True"], b.string("ab")); b.defn("e", k["True"], b.bytearray(b"ab"))
    b.thm(THM, b.const(STMT), b.app(b.const("d"), b.const("e")))
    r = score(b.text(), table)[1]["result"]          # the constants d, e, True and the statement, one application, two literals
    check("a string and a byte array with the same bytes are two nodes", r["expressions"] == 4 + 1 + 2, r)
    for what, line in (("an odd number of digits", '{"byteArrayVal":"0","ie":%d}'), ("capital digits", '{"byteArrayVal":"0A","ie":%d}'),
                       ("another character", '{"byteArrayVal":"0g","ie":%d}'), ("a list of numbers", '{"byteArrayVal":[1],"ie":%d}'),
                       ("another key order", '{"ie":%d,"byteArrayVal":"00"}')):
        b, k = submission(); b.raw(line % b.ne); b.ne += 1
        b.thm(THM, b.const(STMT), k["intro"])
        refused("byte array literal: " + what, b.text(), table, "malformed", 2)
    b, k = submission(); b.raw('{"byteArrayVal":"00","ie":%d}' % (b.ne + 1)); b.ne += 1
    b.thm(THM, b.const(STMT), k["intro"])
    refused("byte array literal with a wrong index", b.text(), table, "bad index", 2)
    for name in ("hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK"):
        text = submission()[0].text()
        refused("an inductive type without " + name, text.replace('"%s":false,' % name, "", 1), table, "bad inductive record", 2)
        refused("the flag %s of a base type changed" % name, "\n".join(
            [l.replace('"%s":false' % name, '"%s":true' % name) for l in with_bytes(b"").text().split("\n")]), table, "but differs", 1)
    refused("an inductive type with isReflexive", submission()[0].text().replace('"isRec":false,', '"isRec":false,"isReflexive":false,', 1),
            table, "bad inductive record", 2)
    try:
        fs.Export({}, format="3.3.0"); unknown = False
    except ValueError:
        unknown = True
    check("an unknown export format in the configuration is an error", unknown)


def main():
    for format in FORMATS:
        print("---- export format " + format)
        use_format(format)
        run_all()
    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


def run_all():
    # ------------------------------------------------------------------ the base table
    b = Builder(); base(b)
    # the real base contains the constants that submissions may not use
    b.opaque("Lean.reduceBool", b.const("Nat"), b.const("Nat.mk"))
    table = os.path.join(TMP, "base.table")
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--config", CONFIG, "table",
                        write("base.ndjson", b.text()), "-o", table, "-q"], capture_output=True)
    info = json.loads(p.stdout) if p.returncode == 0 else {}
    check("table command: 14 base constants", info.get("entries") == 14, p.stderr.decode() + str(info))
    t1, m1, d1 = fs.read_table(table)
    check("table round trip and digest", len(t1) == 14 and d1 == info.get("sha256") and m1 == META["meta"])

    def submission():
        b = Builder(); k = base(b); return b, k

    # ------------------------------------------------------------------ part 1: scoring rules
    b, k = submission()
    b.thm("helper", k["True"], k["intro"])
    b.thm(THM, b.const(STMT), b.const("helper"))
    rc, r, _ = score(b.text(), table)
    check("minimal proof: 2 theorems (26) + 4 constant nodes (36) = 62",
          rc == 0 and r["accepted"] and r["result"] == {"closure": 2, "expressions": 4, "levels": 0, "declBytes": 26,
                                                        "exprBytes": 36, "levelBytes": 0, "score": 62}, r)
    check("base and new counts", r["constants"]["base"] == 13 and r["constants"]["new"] == 2, r["constants"])
    # Board "axioms": everything the theorem depends on.  Besides the two theorems that is the base's
    # True (inductive 8+13, constructor 4) and the definition of the statement (18).  Their types and
    # body add one node, Sort 0 (5), and the level zero (1); the constant True is a main-board node already.
    check("total: the base declarations the theorem depends on are charged too",
          r["total"] == {"closure": 5, "expressions": 5, "levels": 1, "declBytes": 26 + 18 + 8 + 13 + 4,
                         "exprBytes": 36 + 5, "levelBytes": 1, "score": 69 + 41 + 1}, r["total"])
    check("total: base declarations the theorem does not need (Nat, String, the axioms) are not charged",
          r["constants"]["totalClosureByKind"] == {"ctor": 1, "def": 1, "ind": 1, "thm": 2}, r["constants"])
    rc, r3, _ = score(b.text(), table, "--max-total", str(r["total"]["score"]))
    check("--max-total equal to the total: accepted", rc == 0 and r3["total"] == r["total"])
    refused("--max-total below the total", b.text(), table, "the total exceeds", 1, "--max-total", str(r["total"]["score"] - 1))
    check("report carries the hash and size of the bytes that were scored",
          r["export"]["sha256"] == fs.sha256(b.text().encode()).hexdigest() and r["export"]["bytes"] == len(b.text().encode()))
    rc, r2, _ = score(b.text(), table, "--max-score", "62")
    check("--max-score equal to the score: accepted", rc == 0 and r2["result"]["score"] == 62)
    refused("--max-score below the score", b.text(), table, "exceeds 61 canonical bytes", 1, "--max-score", "61")

    def with_defs(defs, lps=("u",), binder="x", bi="default", extra=()):
        """THM := short.{0} d0 d1 ..., where each d_i is a definition of a literal."""
        b, k = submission()
        u = b.param(lps[0]); su = b.sort(u)
        ty = b.pi("X", su, b.pi(binder, b.bvar(0), b.bvar(1), bi), "implicit")
        val = b.lam("X", su, b.lam(binder, b.bvar(0), b.bvar(1), bi), "implicit")
        b.thm("short", ty, val, tuple(lps) + tuple(extra))
        body = b.const("short", [0] * (len(lps) + len(extra)))
        for name, e in defs(b, k):
            b.defn(name, k["Nat"], e)
            body = b.app(body, b.const(name))
        b.thm(THM, b.const(STMT), body)
        return b

    res = lambda b, *o: score(b.text(), table, *o)[1]["result"]
    s0 = res(with_defs(lambda b, k: []))
    s1 = res(with_defs(lambda b, k: [], lps=("longUniverseName",), binder="longIdentifier", bi="instImplicit"))
    check("renaming binders and universe parameters, changing binder info: same score",
          s0 == s1 and s0["levels"] == 2, "%s %s" % (s0, s1))
    # short.{u}: sort(param 0) 5, bvar0 5, bvar1 5, 2 pi 18, 2 lam 18, level param 5; const short.{0} 13, level zero 1
    check("universe levels: parameter 5, zero 1; constant with one level 13",
          s0["levelBytes"] == 6 and s0["exprBytes"] == 5 + 5 + 5 + 18 + 18 + 13 + 9, s0)
    lit = lambda *vals: res(with_defs(lambda b, k: [("d%d" % i, (b.string(v) if isinstance(v, str) else b.nat(v)))
                                                    for i, v in enumerate(vals)]))["score"]
    tot = lambda *vals: score(with_defs(lambda b, k: [("d%d" % i, b.nat(v)) for i, v in enumerate(vals)]).text(), table)[1]
    t1 = tot(7); t0 = tot()
    # the definition (18), its literal (6) and two nodes on the main board; Nat's block (25) and Sort 1,
    # level 1 on the axioms board only (the constant Nat is the definition's type: already a main node)
    check("total minus score grows by exactly the base declarations pulled in (Nat: 25 + 5 + 5)",
          (t1["total"]["score"] - t1["result"]["score"]) - (t0["total"]["score"] - t0["result"]["score"]) == 25 + 5 + 5, (t0, t1))
    check("string payload: 'abcd' costs 3 more than 'a'", lit("abcd") - lit("a") == 3)
    check("natural payload: 256 costs 1 more than 255; 0 costs like 255", lit(256) - lit(255) == 1 and lit(0) == lit(255))
    check("natural payload: 2**64 costs 9 bytes of payload, 2**64-1 costs 8", lit(2**64) - lit(2**64 - 1) == 1 and lit(2**64) - lit(0) == 8)
    check("non-ASCII string counts UTF-8 bytes", lit("α") - lit("a") == 1)
    check("equal literals in two definitions are shared (second definition costs 18 + 9 + 9)", lit(7, 7) - lit(7) == 36)
    # let 13, proj 13, opaque 13, inductive 8 + 13 + constructor 4, recursor 0
    b, k = submission()
    b.structure("S", k["Type"], b.const("S"), b.const("S"))
    b.opaque("o", b.const("S"), b.const("S.mk"))
    x = b.let("x", b.const("S"), b.const("o"), b.proj("S", 0, b.bvar(0)))
    b.defn("d", b.const("S"), x)
    b.thm(THM, b.const(STMT), b.app(b.const("S.rec"), b.const("d")))
    r = score(b.text(), table)[1]
    # nodes: constants S, S.mk, o, d, S.rec, STMT (54); bvar 5; proj 13; let 13; app 9; Sort 1 (5);
    # levels zero (1) and succ zero (5); closure: S, S.mk, S.rec, o, d and the theorem
    check("let 13, projection 13, opaque 13, definition 18, inductive 8+13, constructor 4, recursor 0",
          r["result"] == {"closure": 6, "expressions": 11, "levels": 2, "declBytes": 13 + 18 + 13 + 8 + 13 + 4,
                          "exprBytes": 54 + 5 + 13 + 13 + 9 + 5, "levelBytes": 6,
                          "score": 13 + 18 + 13 + 8 + 13 + 4 + 54 + 5 + 13 + 13 + 9 + 5 + 6}, r["result"])
    # the same universe-polymorphic term used by declarations that number its parameter differently
    b, k = submission()
    u = b.param("u"); su = b.sort(u); body = b.pi("X", su, b.bvar(0))
    b.thm("p1", body, body, lps=("u",))
    b.thm("p2", body, body, lps=("u", "v"))          # u is still parameter 0: nothing new but the declaration
    b.thm("p3", body, body, lps=("w", "u"))          # u is parameter 1: a new level, sort and pi
    z = b.level("succ", 0)
    b.thm(THM, b.const(STMT), b.app(b.app(b.const("p1", [z]), b.const("p2", [z, z])), b.const("p3", [z, z])))
    r = score(b.text(), table)[1]["result"]
    check("a universe parameter counts by its position in the owning declaration",
          r["levels"] == 4 and r["levelBytes"] == 5 + 5 + 5 + 1
          and r["exprBytes"] == (5 + 5 + 9) + (5 + 9) + (13 + 17 + 17 + 9 + 9) + 9, r)
    # an unused new theorem is not charged, and it is not allowed either
    b = with_defs(lambda b, k: [])
    b.thm("unused", b.const("True"), b.const("True.mk"))
    refused("new declaration that the theorem does not need", b.text(), table, "not needed by", 1)
    # binder names are not part of the base hash: a base declaration exported with other binder names is still base
    limits = dict(fs.DEFAULT_LIMITS)
    h = lambda b: [c.hash for c in (lambda ex: ex.order)(fs.Export(limits, format=FORMAT).load(write("a.ndjson", b.text())))
                   if c.type is not None][-2]
    check("declaration hash ignores binder names and binder info",
          h(with_defs(lambda b, k: [])) == h(with_defs(lambda b, k: [], binder="other", bi="strictImplicit")))
    check("declaration hash sees universe parameter names",
          h(with_defs(lambda b, k: [])) != h(with_defs(lambda b, k: [], lps=("w",))))

    # ------------------------------------------------------------------ part 2: what the hash covers
    hash_coverage()

    # ------------------------------------------------------------------ part 3: refused inputs
    def good():
        b, k = submission()
        b.thm("helper", k["True"], k["intro"])
        return b, k

    def finish(b):
        b.thm(THM, b.const(STMT), b.const("helper"))
        return b.text()

    M = 2; R = 1          # exit status: malformed, rule violation
    b, k = good(); b.raw('{"app":{"arg":0,"fn":%d},"ie":%d}' % (b.ne + 5, b.ne)); b.ne += 1
    refused("forward reference", finish(b), table, "bad index", M)
    b, k = good(); b.raw('{"app":{"arg":0,"fn":0},"ie":%d}' % (b.ne - 1))
    refused("repeated expression index", finish(b), table, "bad index", M)
    b, k = good(); b.raw('{"app":{"arg":0,"fn":0},"ie":%d}' % (b.ne + 1))
    refused("gap in expression indices", finish(b), table, "bad index", M)
    for what, line in [("boolean where an index is expected", '{"app":{"arg":true,"fn":0},"ie":%d}'),
                       ("floating-point index", '{"app":{"arg":0.0,"fn":0},"ie":%d}'),
                       ("exponent notation", '{"app":{"arg":0e0,"fn":0},"ie":%d}'),
                       ("negative index", '{"app":{"arg":-1,"fn":0},"ie":%d}'),
                       ("duplicate JSON key", '{"app":{"arg":0,"fn":0,"fn":1},"ie":%d}'),
                       ("whitespace", '{"app": {"arg":0,"fn":0},"ie":%d}'),
                       ("other key order", '{"ie":%d,"app":{"arg":0,"fn":0}}'),
                       ("leading zero in an index", '{"app":{"arg":0,"fn":00},"ie":%d}'),
                       ("extra key", '{"app":{"arg":0,"fn":0},"ie":%d,"x":1}'),
                       ("natural literal with leading zeros", '{"ie":%d,"natVal":"007"}'),
                       ("natural literal as a number", '{"ie":%d,"natVal":7}'),
                       ("non-ASCII digits in a natural literal", '{"ie":%d,"natVal":"' + chr(0x661) + '"}'),
                       ("lone surrogate in a string literal", '{"ie":%d,"strVal":"' + chr(92) + 'ud800"}'),
                       ("string with a non-canonical escape", '{"ie":%d,"strVal":"' + chr(92) + 'u0041"}'),
                       ("string with an unescaped quote", '{"ie":%d,"strVal":"a"b"}'),
                       ("metadata node", '{"ie":%d,"mdata":{"data":{},"expr":0}}'),
                       ("let with the nondep flag set", '{"ie":%d,"letE":{"body":0,"name":0,"nondep":true,"type":0,"value":0}}'),
                       ("unknown binder info", '{"ie":%d,"lam":{"binderInfo":"other","body":0,"name":0,"type":0}}'),
                       ("unknown expression kind", '{"ie":%d,"mystery":0}'),
                       ("carriage return before the newline", '{"ie":%d,"sort":0}' + chr(13))]:
        b, k = good(); b.raw(line % b.ne); b.ne += 1
        refused(what, finish(b), table, "malformed", M)
    b, k = good(); b.raw('{"ie":%d,"natVal":"%s"}' % (b.ne, "9" * (fs.DEFAULT_LIMITS["max_nat_digits"] + 1))); b.ne += 1
    refused("oversized natural literal", finish(b), table, "natural-number literal", M)
    b, k = good(); b.raw('{"ie":%d,"strVal":"%s"}' % (b.ne, "a" * (fs.DEFAULT_LIMITS["max_line_bytes"] + 10))); b.ne += 1
    refused("line longer than the limit", finish(b), table, "longer than", M)
    b, k = good()
    refused("missing final newline", finish(b).rstrip("\n"), table, "no final newline", M)
    b, k = good()
    refused("invalid UTF-8", finish(b).encode("utf-8").replace(b"helper", b"help\xff\xfe", 1), table, "malformed", M)
    b, k = good()
    refused("NUL byte in a name", finish(b).encode("utf-8").replace(b"helper", b"help\x00r", 1), table, "malformed", M)
    b, k = good(); b.raw('{"in":%d,"str":{"pre":0,"str":"True"}}' % b.nn); b.nn += 1
    refused("the same name under two indices", finish(b), table, "same name occurs twice", M)
    b, k = good(); b.raw("[" * 100000 + "]" * 100000)
    refused("deeply nested JSON", finish(b), table, "malformed", M)
    b, k = good(); b.raw('{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0},"x":1}')
    refused("declaration line with an extra key", finish(b), table, "unexpected keys", M)
    b, k = good(); b.thm("helper", k["True"], k["intro"])
    refused("constant declared twice", finish(b), table, "declared twice", M)
    b, k = good(); b.thm("loop", k["True"], b.const("loop"))
    refused("theorem that refers to itself", finish(b), table, "used before it is declared", M)
    b, k = good(); b.thm("early", k["True"], b.const("later")); b.thm("later", k["True"], k["intro"])
    refused("constant used before its declaration", finish(b), table, "used before it is declared", M)
    b, k = good(); c = b.const("nowhere"); b.thm(THM, b.const(STMT), c)
    refused("constant never declared", b.text(), table, "used before it is declared", M)
    b2, k2 = good(); body = finish(b2); n = b2.nn
    refused("constant named after the last declaration",
            body + '{"in":%d,"str":{"pre":0,"str":"ghost"}}\n{"const":{"name":%d,"us":[]},"ie":%d}\n' % (n, n, b2.ne),
            table, "never declared", M)
    b, k = good(); b.thm("open", k["True"], b.bvar(0))
    refused("loose bound variable in a declaration", finish(b), table, "loose bound variable", M)
    b, k = good(); b.thm("open", b.pi("x", k["True"], b.bvar(1)), k["intro"])
    refused("loose bound variable under a binder", finish(b), table, "loose bound variable", M)
    b, k = good(); u = b.param("v"); b.thm("poly", b.sort(u), k["intro"])
    refused("universe parameter not bound by its declaration", finish(b), table, "does not bind", M)
    b, k = good(); n = b.name("dup"); u = b.name("u")
    b.emit({"thm": {"all": [n], "levelParams": [u, u], "name": n, "type": k["True"], "value": k["intro"]}})
    refused("repeated universe parameter", finish(b), table, "universe parameters", M)
    b, k = good(); ps = ["u%d" % i for i in range(65)]
    b.thm("wide", k["True"], k["intro"], lps=ps)
    refused("more than 64 universe parameters", finish(b), table, "universe parameters", M)
    b, k = good()
    other = [f for f in FORMATS if f != FORMAT][0]
    refused("another format version", finish(b).replace('"format":{"version":"%s"}' % FORMAT, '"format":{"version":"%s"}' % other),
            table, "pinned Lean and lean4export", M)
    if FORMAT == "3.1.0":
        b, k = good(); b.raw('{"byteArrayVal":"00","ie":%d}' % b.ne); b.ne += 1
        refused("a byte array literal in an export of format 3.1.0", finish(b), table, "malformed", M)
    b, k = good()
    refused("another Lean version", finish(b).replace('"version":"4.34.1"', '"version":"4.34.0"'), table,
            "pinned Lean and lean4export", M)
    b, k = good()
    refused("no meta line", "\n".join(finish(b).split("\n")[1:]), table, "bad meta line", M)
    b, k = good(); i = b.name("Bad"); c = b.name("Bad.mk"); other = b.name("Bad.other")
    b.emit({"inductive": {"types": [{"all": [i], "ctors": [other], "isRec": False, **flags(), "isUnsafe": False,
                                      "levelParams": [], "name": i, "numIndices": 0, "numNested": 0, "numParams": 0, "type": k["prop"]}],
                          "ctors": [{"cidx": 0, "induct": i, "isUnsafe": False, "levelParams": [], "name": c, "numFields": 0,
                                     "numParams": 0, "type": k["True"]}], "recs": []}})
    refused("constructor not listed by its type", finish(b), table, "inductive block", M)
    refused("empty file", "", table, "bad meta line", M)

    b, k = good(); b.axiom("cheat", b.const(STMT)); b.thm(THM, b.const(STMT), b.const("cheat"))
    refused("new axiom", b.text(), table, "new axiom cheat", R)
    rc, r, _ = score(b.text(), table)
    check("no score and no total are reported for a proof with a new axiom", r["result"] is None and r["total"] is None)
    b, k = good(); b.axiom("sorryAx", k["True"])
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("sorryAx")))
    refused("sorryAx", b.text(), table, "axiom sorryAx is not permitted", R)
    b = Builder(); prop = b.sort(0); t = b.const("True"); b.structure("True", prop, t, t)
    b.defn(STMT, prop, t)
    b.axiom("propext", b.const(STMT))                         # a permitted NAME with another statement
    b.thm(THM, b.const(STMT), b.const("propext"))
    refused("permitted axiom name, other statement", b.text(), table, "propext has the name of a base declaration but differs", R)
    b = Builder(); prop = b.sort(0); t = b.const("True"); b.structure("True", prop, t, t)
    f = b.const("False"); b.structure("False", prop, f, f)
    b.defn(STMT, prop, b.pi("h", f, f))                       # the statement redefined as False -> False
    b.thm(THM, b.const(STMT), b.lam("h", f, b.bvar(0)))
    refused("statement redefined", b.text(), table, STMT + " has the name of a base declaration but differs", R)
    b = Builder(); prop = b.sort(0); t = b.const("True"); b.structure("True", prop, t, t)
    b.defn(STMT, prop, t)
    b.defn("Nat", prop, t)                                    # Nat redefined (the base has an inductive type)
    b.thm(THM, b.const(STMT), b.app(b.const("True.mk"), b.const("Nat")))
    refused("base name reused with other content", b.text(), table, "Nat has the name of a base declaration but differs", R)
    b, k = good(); b.thm(THM, k["True"], k["intro"])
    refused("the theorem proves something else", b.text(), table, "is not a theorem without universe parameters whose type", R)
    b, k = good(); b.defn(THM, b.const(STMT), b.const("helper"))
    refused("the theorem is a definition", b.text(), table, "is not a theorem", R)
    b, k = good(); b.thm(THM, b.const(STMT), b.const("helper"), lps=("u",))
    refused("the theorem has a universe parameter", b.text(), table, "is not a theorem without universe parameters", R)
    b, k = good(); b.defn("alias", k["prop"], b.const(STMT)); b.thm(THM, b.const("alias"), b.const("helper"))
    refused("the type is only definitionally the statement", b.text(), table, "whose type is the constant", R)
    b, k = good(); b.thm("Other." + THM, b.const(STMT), b.const("helper"))
    refused("the theorem is in another namespace", b.text(), table, "does not declare " + THM, R)
    b, k = good(); b.defn("risky", k["True"], k["intro"], safety="unsafe")
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("risky")))
    refused("unsafe definition", b.text(), table, "unsafe or partial declaration risky", R)
    b, k = good(); b.defn("risky", k["True"], k["intro"], safety="partial")
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("risky")))
    refused("partial definition", b.text(), table, "unsafe or partial declaration risky", R)
    b, k = good(); b.opaque("risky", k["True"], k["intro"], unsafe=True)
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("risky")))
    refused("unsafe opaque", b.text(), table, "unsafe or partial declaration risky", R)
    b, k = good(); b.structure("U", k["prop"], b.const("U"), b.const("U"), unsafe=True)
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("U.mk")))
    refused("unsafe inductive type", b.text(), table, "unsafe or partial declaration U", R)
    b, k = good(); b.quot("MyQuot", k["Type"], "type")
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("MyQuot")))
    refused("new quotient declaration", b.text(), table, "new quotient declaration MyQuot", R)
    b, k = good(); b.opaque("Lean.reduceBool", b.const("Nat"), b.const("Nat.mk"))
    b.thm(THM, b.const(STMT), b.app(b.const("helper"), b.const("Lean.reduceBool")))
    refused("Lean.reduceBool, although it is a base declaration", b.text(), table, "forbidden constant Lean.reduceBool", R)
    b, k = good(); b.thm("Lean.trustCompiler", k["True"], k["intro"])
    b.thm(THM, b.const(STMT), b.const("Lean.trustCompiler"))
    refused("a new declaration named like a forbidden constant", b.text(), table, "forbidden constant Lean.trustCompiler", R)

    # the published table is pinned: without --unpinned-table another table is refused
    b, k = good(); path = write("pin.ndjson", finish(b))
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--config", CONFIG, "score", path,
                        "--base-table", table, "-q", "--json", os.path.join(TMP, "pin.json")], capture_output=True)
    check("a base table other than the published one is refused",
          p.returncode == 2 and "not the published one" in json.load(open(os.path.join(TMP, "pin.json")))["problems"][0])

    # probe
    b, k = good(); path = write("probe.ndjson", finish(b))
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--config", CONFIG, "probe", path], capture_output=True)
    check("probe finds the theorem", p.returncode == 0 and json.loads(p.stdout)["theoremFound"])
    b, k = good(); b.thm("Other." + THM, b.const(STMT), b.const("helper")); path = write("probe.ndjson", b.text())
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--config", CONFIG, "probe", path], capture_output=True)
    check("probe: no such theorem", p.returncode == 2 and "does not contain a theorem" in json.loads(p.stdout)["problem"])

    # ------------------------------------------------------------------ part 4: hostile shapes
    # (a) 40,000 natural literals that all have the same Python integer hash (multiples of 2**61 - 1,
    #     which are also congruent modulo 2**64 in pairs): the reference scorer needed 51 s for these.
    b, k = submission(); body = k["intro"]
    for i in range(40000):
        b.defn("n%d" % i, k["Nat"], b.nat(i * (2**61 - 1) * 2**64))
        body = b.app(body, b.const("n%d" % i))
    b.thm(THM, b.const(STMT), body)
    rc, r, dt = score(b.text(), table)
    check("40,000 literals with colliding integer hashes: %.1f s" % dt, rc == 0 and dt < 20 and r["result"]["closure"] == 40001, r.get("problems"))
    # (b) a chain of depth 300,000 (the reference scorer: 285 s at depth 100,000)
    b, k = submission(); e = k["intro"]; f = b.const("True.rec")
    for _ in range(300000):
        e = b.app(f, e)
    b.thm(THM, b.const(STMT), e)
    rc, r, dt = score(b.text(), table)
    check("unary chain of depth 300,000: %.1f s" % dt, rc == 0 and dt < 20 and r["result"]["expressions"] == 300003, r.get("problems"))
    # (c) 2,000 declarations sharing one closed term of 100,000 nodes
    b, k = submission(); e = k["intro"]; f = b.const("True.rec")
    for _ in range(100000):
        e = b.app(f, e)
    body = k["intro"]
    for i in range(2000):
        b.thm("s%d" % i, k["True"], e)
        body = b.app(body, b.const("s%d" % i))
    b.thm(THM, b.const(STMT), body)
    rc, r, dt = score(b.text(), table)
    check("2,000 declarations sharing a term of 100,000 nodes: %.1f s" % dt, rc == 0 and dt < 20, r.get("problems"))
    # (d) the same with a universe parameter in the shared term and a different parameter list in
    #     every declaration (the shared parameter keeps its position)
    b, k = submission(); u = b.param("u"); e = b.sort(u); f = b.const("True.rec")
    for _ in range(100000):
        e = b.app(f, e)
    body = k["intro"]; z = b.level("succ", 0)
    for i in range(2000):
        b.thm("s%d" % i, k["True"], e, lps=("u", "v%d" % i))
        body = b.app(body, b.const("s%d" % i, [z, z]))
    b.thm(THM, b.const(STMT), body)
    rc, r, dt = score(b.text(), table)
    check("2,000 declarations with different parameter lists sharing a polymorphic term: %.1f s" % dt,
          rc == 0 and dt < 20 and r["result"]["expressions"] == 100002 + 4001 + 2 and r["result"]["levels"] == 3,
          r.get("result") or r.get("problems"))
    # (e) a universe level nested 200,000 deep, and a constant with 5,000 universe levels
    b, k = submission(); l = 0
    for _ in range(200000):
        l = b.level("succ", l)
    b.thm("deep", b.sort(l), k["intro"])
    b.thm(THM, b.const(STMT), b.app(b.const("deep"), b.const("True.mk", list(range(1, 5001)))))
    rc, r, dt = score(b.text(), table)
    check("universe level of depth 200,000 and a constant with 5,000 levels: %.1f s" % dt,
          rc == 0 and dt < 20 and r["result"]["levels"] == 200001, r.get("result") or r.get("problems"))
    # (f) 200,000 numeric name components
    b, k = submission()
    for i in range(200000):
        b.name("x.%d" % (i + 1))
    b.thm("helper", k["True"], k["intro"])
    rc, r, dt = score(finish(b), table)
    check("200,000 numeric names: %.1f s" % dt, rc == 0 and dt < 20, r.get("problems"))

    # ------------------------------------------------------------------ part 5: limits
    b, k = submission(); e = k["intro"]; f = b.const("True.rec")
    for _ in range(1500000):
        e = b.app(f, e)
    b.thm(THM, b.const(STMT), e)
    big = b.text()
    refused("time limit: a 1.5-million-line export with a 1 s limit", big, table, "limit: time limit", 2, "--seconds", "1")
    small = dict(CFG); small.pop("_sha256")
    small["limits"] = json.loads(json.dumps(CFG["limits"])); small["limits"]["scorer"]["max_memory_mb"] = 200
    refused("memory limit: the same export with 200 MB", big, table, "limit: more than 200 MB", 2,
            config=write("small.json", json.dumps(small)))
    small["limits"]["scorer"].update(max_memory_mb=12000, max_expressions=1000)
    refused("expression count limit", big, table, "more than 1000 expressions", 2, config=write("small.json", json.dumps(small)))
    b, k = submission(); e = k["True"]
    for i in range(3000):
        e = b.lam("x%d" % i, k["True"], e)
    b.thm(THM, b.const(STMT), e)
    refused("expression count limit, lambdas only", b.text(), table, "more than 1000 expressions", 2,
            config=write("small.json", json.dumps(small)))
    small["export"] = dict(CFG["export"]); small["export"]["max_bytes"] = 1000
    refused("export size limit", big, table, "the limit is 1000", 2, config=write("small.json", json.dumps(small)))
    env = dict(os.environ, PYTHONHASHSEED="0")
    p = subprocess.run([sys.executable, os.path.join(JUDGE, "fltscore.py"), "--config", CONFIG, "score", write("x.ndjson", big),
                        "--base-table", table, "--unpinned-table", "-q"], capture_output=True, env=env)
    check("refuses to run without hash randomization", p.returncode != 0 and b"hash randomization" in p.stderr)

    # ------------------------------------------------------------------ part 6: format 3.2.0
    if FORMAT == "3.2.0":
        new_in_320(table, submission)


if __name__ == "__main__":
    sys.exit(main())
