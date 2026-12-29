#!/usr/bin/env python3
"""
make_record.py -- write the record file that the site generator reads (site/README.md).

  make_record.py --board NAME --verdict FILE --source-stats FILE --submission FILE --record N
                 --entry E --date YYYY-MM-DD --commit SHA [--label TEXT] [--pr N]
                 [--export-url URL] [--export-zst FILE | --zst-bytes N]
                 [--build-json FILE] [--source-dir DIR] --out FILE

  --verdict       verdict.json written by judge.py; its verdict must be "record"
  --source-stats  the JSON written by check_source.py --json for the same tree
  --submission    the metadata file of the same commit (submitter, models, summary), as
                  check_source.py --extract writes it
  --board         the board the record belongs to (judge/config.json, "boards"); it must
                  be the board of the verdict and of the source statistics.  Records are
                  numbered separately on each board.
  --record N      number of the record on its board (0 is the baseline)
  --entry E       the entry number of the submission: the same on every board on which one
                  commit sets a record, and one more than the largest so far for a new one
                  (the record workflow computes it, .github/scripts/fltci.py entry_for)
  --commit SHA    the commit that holds the proof (40 hexadecimal digits)
  --label         short name of the entry (optional; left out of the record if not given)
  --export-zst    the compressed export that is published with the record (for its size)
  --source-dir    ORGANIZERS, for the history of a new board only: the proof of the record
                  is in this directory of its commit (that of another board), and the
                  source statistics are for it.  Used for records 0 to 7 of the board tokens,
                  whose proofs are in proof/ at the commits of main-0000 to main-0007, and for
                  records 0 to 12 of the board cost, whose proofs are in proof-axioms/ at the
                  commits of records of the board axioms.

The record has these keys (site/README.md is the authority on the schema):
  "board"         a board of judge/config.json: "main", "axioms", "tokens", "cost" or "lines"
  "record"        N
  "entry"         E (records published before entry numbers existed have none; their entry
                  is derived from the commits, see derive_entries in .github/scripts/fltci.py)
  "label"         only if --label was given
  "date", "submitter", "models", "summary"
  "score"         canonical bytes above the frozen base (the number of board "main")
  "fields"        closure, expressions, levels, declBytes, exprBytes, levelBytes of "score"
  "total"         the same proof measured from the axioms (the number of board "axioms"):
                  an object with score, closure, expressions, levels, declBytes, exprBytes,
                  levelBytes
  "source"        commit, dir (the proof directory at that commit), modules, lines, code_lines,
                  bytes, and tokens (the source tokens of judge/flttokens.py) when the source
                  statistics have them; on board "lines" the tokens that its counter counted
  "export"        sha256, bytes, zst_bytes, url
  "verification"  build_seconds, kernels: [{name, result: "pass", seconds}]
  "pr"            number or null
  "cost"          only on board "cost": instructions (the number that the judge counted), lean (the
                  version of Lean whose kernel was counted) and counter (the program that counted)
  "lines"         only on board "lines": lines (the number of lines that was counted) and counter (the
                  program that counted)
"score" and "fields" are the main-board numbers on every board, measured on the base of the board.
The number that is ranked is "score" on board "main", "total"."score" on board "axioms",
"source"."tokens" on board "tokens", "cost"."instructions" on board "cost" and "lines"."lines"
on board "lines".  On board "tokens" the verdict's score must equal the token count of the source
statistics, and on the boards "cost" and "lines" the count of the verdict.

Refuses to write anything unless the verdict is a record with every kernel passed, and
unless the result satisfies the constraints of the site's schema.  Standard library only.
"""
import argparse, datetime, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from cfg import for_board
from textclean import clean_text

MAX_INT = 2**53 - 1
LIMITS = {"label": 40, "submitter": 80, "model": 60, "summary": 300}
MAX_MODELS = 8
RE_KERNEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9 ._+-]{0,39}")
FIELD_KEYS = ("closure", "expressions", "levels", "declBytes", "exprBytes", "levelBytes")


class Refuse(Exception):
    pass


def load(path, what):
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError) as e:
        raise Refuse("cannot read %s: %s" % (what, e))
    if not isinstance(data, dict):
        raise Refuse("%s is not a JSON object" % what)
    return data


def integer(x, what, lo=0):
    if type(x) is not int or not lo <= x <= MAX_INT:
        raise Refuse("%s must be an integer of at least %d, got %r" % (what, lo, x))
    return x


def text(x, kind, what):
    if not isinstance(x, str) or not x:
        raise Refuse("%s must be a non-empty string" % what)
    cleaned = clean_text(x, LIMITS[kind])
    if not cleaned:
        raise Refuse("%s is empty once cleaned" % what)
    return cleaned


def build(a):
    v = load(a.verdict, "the verdict"); st = load(a.source_stats, "the source statistics")
    sub = load(a.submission, "the metadata file")
    if v.get("verdict") != "record" or v.get("valid") is not True or v.get("record") is not True:
        raise Refuse("the verdict is %r, not a record" % v.get("verdict"))
    cfg = load(os.path.join(HERE, "config.json"), "config.json")
    boards = cfg["boards"]
    if a.board not in boards or v.get("board") != a.board:
        raise Refuse("the verdict is for board %r, not %r" % (v.get("board"), a.board))
    cfg = for_board(cfg, a.board)
    proof_dir = boards[a.board]["proof_dir"]
    source_board = a.board
    if a.source_dir is not None:
        other = [b for b, c in boards.items() if c["proof_dir"] == a.source_dir]
        if not other:
            raise Refuse("--source-dir must be the directory of a board")
        proof_dir, source_board = a.source_dir, other[0]
    if st.get("board") != source_board or st.get("proof_dir") != proof_dir:
        raise Refuse("the source statistics are for board %r, not %r" % (st.get("board"), source_board))
    if not (v.get("base_table") or {}).get("pinned"):
        raise Refuse("the verdict was made with a base table other than the published one")
    if st.get("ok") is not True or st.get("mode") != "tree":
        raise Refuse("the source check did not pass")
    fields = v.get("main") or {}
    out_fields = {k: integer(fields.get(k), "main." + k) for k in FIELD_KEYS}
    score = integer(fields.get("score"), "main.score", 1)
    if score != out_fields["declBytes"] + out_fields["exprBytes"] + out_fields["levelBytes"]:
        raise Refuse("the score is not the sum of its parts")
    t = v.get("total") or {}
    total = {"score": integer(t.get("score"), "total.score", 1)}
    total.update((k, integer(t.get(k), "total." + k)) for k in FIELD_KEYS)
    if total["score"] != total["declBytes"] + total["exprBytes"] + total["levelBytes"] or total["score"] < score:
        raise Refuse("the total is not the sum of its parts, or is below the score")
    stats = st.get("stats") or {}
    tokens = stats.get("tokens")
    if tokens is not None:
        tokens = integer(tokens, "tokens", 1)
    ranked = boards[a.board]["ranked"]
    if ranked == "tokens" and tokens is None:
        raise Refuse("the source statistics have no token count, and board %s is ranked by it" % a.board)
    cost = None
    if ranked == "instructions":
        cost = {"instructions": integer(v.get("instructions"), "the verdict's count of the instructions", 1),
                "lean": cfg["judging"]["lean_version"], "counter": cfg["judging"]["counter"]}
    lines = None
    if ranked == "lines":                         # both numbers are those of the counter of the board
        lines = {"lines": integer(v.get("lines"), "the verdict's count of the lines", 1),
                 "counter": boards[a.board]["line_counter"]["name"]}
        tokens = integer(v.get("tokens"), "the verdict's count of the tokens", 1)
    want = {"result": score, "total": total["score"], "tokens": tokens,
            "instructions": cost and cost["instructions"], "lines": lines and lines["lines"]}.get(ranked)
    if want is None or v.get("score") != want:
        raise Refuse("the verdict's ranked score does not match its board")
    kernels = []
    for k in v.get("kernels") or []:
        if k.get("result") != "pass":
            raise Refuse("kernel %r did not pass" % k.get("name"))
        if not isinstance(k.get("name"), str) or not RE_KERNEL.fullmatch(k["name"]):
            raise Refuse("bad kernel name %r" % k.get("name"))
        kernels.append({"name": k["name"], "result": "pass", "seconds": round(float(k["seconds"]), 1)})
    if not 1 <= len(kernels) <= 8 or len(set(k["name"] for k in kernels)) != len(kernels):
        raise Refuse("the verdict must list between 1 and 8 distinct kernels")
    source = {"commit": a.commit, "dir": proof_dir, "modules": integer(stats.get("modules"), "modules", 1),
              "lines": integer(stats.get("lines"), "lines", 1),
              "code_lines": integer(stats.get("code_lines"), "code_lines", 1),
              "bytes": integer(stats.get("bytes"), "bytes", 1)}
    if tokens is not None:
        source["tokens"] = tokens
    if not re.fullmatch(r"[0-9a-f]{40}", a.commit):
        raise Refuse("--commit must be 40 lowercase hexadecimal digits")
    if source["code_lines"] > source["lines"]:
        raise Refuse("more code lines than lines")
    e = v.get("export") or {}
    if not isinstance(e.get("sha256"), str) or not re.fullmatch(r"[0-9a-f]{64}", e["sha256"]):
        raise Refuse("the verdict has no export hash")
    if a.export_zst:
        zst = os.path.getsize(a.export_zst)
    elif a.zst_bytes is not None:
        zst = a.zst_bytes
    else:
        zst = e.get("zst_bytes")
    if zst is None:
        raise Refuse("the size of the compressed export is unknown: give --export-zst or --zst-bytes")
    build_seconds = 0
    b = load(a.build_json, "build.json") if a.build_json else (v.get("build") or {})
    s = (b.get("seconds") if a.build_json else b) or {}
    if isinstance(s, dict):
        x = s.get("build") if a.build_json else s.get("seconds")
        if isinstance(x, (int, float)) and not isinstance(x, bool) and 0 <= x <= 10**7:
            build_seconds = round(float(x), 1)
    try:
        datetime.date.fromisoformat(a.date)
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", a.date):
            raise ValueError
    except ValueError:
        raise Refuse("--date must be a calendar date YYYY-MM-DD")
    models = sub.get("models")
    if not isinstance(models, list) or len(models) > MAX_MODELS:
        raise Refuse("the metadata file: models must be a list of at most %d strings" % MAX_MODELS)
    n = integer(a.record, "--record")
    record = {"board": a.board, "record": n, "entry": integer(a.entry, "--entry", 0)}
    if a.label is not None:
        record["label"] = text(a.label, "label", "--label")
    record.update({
        "date": a.date,
        "submitter": text(sub.get("submitter"), "submitter", "submitter"),
        "models": [text(m, "model", "models") for m in models],
        "summary": text(sub.get("summary"), "summary", "summary"),
        "score": score,
        "fields": out_fields,
        "total": total,
        **({"cost": cost} if cost else {}),
        **({"lines": lines} if lines else {}),
        "source": source,
        "export": {"sha256": e["sha256"], "bytes": integer(e.get("bytes"), "export.bytes", 1),
                   "zst_bytes": integer(zst, "export.zst_bytes", 1), "url": a.export_url},
        "verification": {"build_seconds": build_seconds, "kernels": kernels},
        "pr": integer(a.pr, "--pr", 1) if a.pr is not None else None,
    })
    if a.export_url is not None and (not isinstance(a.export_url, str) or len(a.export_url) > 300
                                     or not a.export_url.startswith("https://github.com/")):
        raise Refuse("--export-url must be an https://github.com/ link of at most 300 characters")
    return record


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--verdict", required=True); ap.add_argument("--source-stats", required=True)
    ap.add_argument("--submission", required=True); ap.add_argument("--record", type=int, required=True)
    ap.add_argument("--entry", type=int, required=True)
    ap.add_argument("--date", required=True); ap.add_argument("--commit", required=True)
    ap.add_argument("--board", required=True)
    ap.add_argument("--source-dir", help="ORGANIZERS: the proof is in this directory of the commit (history of a new board)")
    ap.add_argument("--label"); ap.add_argument("--pr", type=int); ap.add_argument("--export-url")
    ap.add_argument("--export-zst"); ap.add_argument("--zst-bytes", type=int); ap.add_argument("--build-json")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    try:
        record = build(a)
    except Refuse as e:
        print("make_record: refused: %s" % e, file=sys.stderr)
        return 1
    data = json.dumps(record, indent=2, ensure_ascii=False) + "\n"
    if len(data.encode("utf-8")) > 64 * 1024:
        print("make_record: refused: the record is larger than 64 KiB", file=sys.stderr)
        return 1
    with open(a.out, "w", encoding="utf-8") as f:
        f.write(data)
    print("make_record: wrote %s (board %s, record %d, score %d, total %d, tokens %s, instructions %s, lines %s)"
          % (a.out, record["board"], record["record"], record["score"], record["total"]["score"],
             record["source"].get("tokens"), record.get("cost", {}).get("instructions"), record.get("lines", {}).get("lines")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
