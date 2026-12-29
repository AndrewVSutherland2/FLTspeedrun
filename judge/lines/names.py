#!/usr/bin/env python3
"""
names.py -- compares the declarations that the counter of the lines saw in the source with those that the build
made.  Both read the files with the same parser.  If they did not read a file in the same way, the build has
declarations that the counter did not count, and this is where it shows.

The build's side is the export: every declaration that the theorem needs and that is not in the base
(fltscore.py --new-names).  A declaration that the theorem does not need is not in it, so names are looked for in one
direction only, from the export to the source.  A name of the export is explained if
  1. the counter saw it: a declaration, an alias, a field of a structure, the projection to a parent, or, for
     a declaration with the attribute simps, a name that begins with its name and "_".  The name of a private
     declaration has the module in it, and the counter must have seen it in that file;
  2. it is what Lean derives from an explained name, a constructor or a base declaration: Foo.match_1, Foo._proof_2,
     Foo.casesOn, Foo.eq_1, Foo.mk.inj, ... (AUXILIARY);
  3. a component of it begins with "inst": the name that Lean gives to an instance without a name.  There
     must not be more of these than the counter saw instances without a name.
Constructors and recursors are not looked at: their inductive type is.

The result is information for the people who look at the verdict and changes nothing in it: some attributes, such as
to_additive, make declarations with names of their own, which are not explained.  Standard library only.
"""
import re

AUXILIARY = re.compile(
    r"_(?:proof|aux|simp|abel|ring|omega|lam|elam|sparseCasesOn|f|unary|mutual|unsafe_rec|override|closed|spec|redArg|boxed)(?:_\d+)*"
    r"|(?:match|eq|hcongr|proof)_\d+(?:_\d+)*|eq_def|eq_unfold|congr_simp|congr|casesOn|recOn|rec|below|brecOn|binductionOn|ibelow|go|eq"
    r"|noConfusion|noConfusionType|ctorIdx|ctorElim|ctorElimType|toCtorIdx|ofNat|elim|inj|injEq|sizeOf_spec|induct|induct_unfolding|fun_cases"
    r"|mutual_induct|partial_correctness|ext|ext_iff|splitter")
PRIVATE = re.compile(r"_private\.(.+?)\.0\.(.*)", re.S)
SHOWN = 20


def in_table(table, wanted):
    """Those of the wanted names that are declarations of the base (the base table, one line for each)."""
    found = set()
    if wanted:
        with open(table, encoding="utf-8", errors="replace") as f:
            for line in f:
                name = line.rstrip("\n").rsplit("\t", 1)[-1]
                if name in wanted:
                    found.add(name)
    return found


def compare(new, seen, table):
    """new: [[kind, name], ...] of the export; seen: "names" of the report of measure.py; table: the base table.
    Returns {"checked", "unexplained", "examples", "instances", "instances_seen"}."""
    files, begun = {}, set()
    for f, names in seen["files"].items():
        for n in names:
            if n.endswith("_*"):
                begun.add(n[:-1])
            files.setdefault(n, set()).add(f)
    split = lambda name: (lambda m: (m[1].replace(".", "/") + ".lean", m[2]) if m else (None, name))(PRIVATE.fullmatch(name))
    known = set(files) | {split(n)[1] for k, n in new if k == "ctor"}
    checked, instances, open_, bad = 0, set(), [], []
    for kind, full in new:
        if kind in ("ctor", "rec"):
            continue
        checked += 1
        file, name = split(full)
        if name in files:
            if file is not None and file not in files[name]:
                bad.append(full)
            continue
        parts = name.split(".")
        n = len(parts)
        explained = lambda x: x in known or any(c == "_" and x[:i + 1] in begun for i, c in enumerate(x))
        stem = name
        while not explained(stem) and n > 1 and AUXILIARY.fullmatch(parts[n - 1]):
            n -= 1
            stem = ".".join(parts[:n])
        if explained(stem):
            continue
        i = next((i for i in range(n) if parts[i].startswith("inst")), None)
        if i is not None:
            instances.add(".".join(parts[:i + 1]))
        else:
            open_.append((full, stem if n < len(parts) else None))
    base = in_table(table, {s for _, s in open_ if s})
    bad += [full for full, s in open_ if s not in base]
    if len(instances) > seen["unnamed"]:
        bad += sorted(instances)[seen["unnamed"]:]
    return {"checked": checked, "unexplained": len(bad), "examples": sorted(bad)[:SHOWN], "instances": len(instances),
            "instances_seen": seen["unnamed"]}
