#!/usr/bin/env python3
"""Read one value from judge/config.json, for the shell scripts, and the bases (for_board), for all programs.

  cfg.py [--board NAME] KEY.SUBKEY...   print the value (a list is printed one item per line)
  cfg.py --sha256                       print the SHA-256 of config.json itself
  cfg.py --board-of DIR                 print the board whose proof directory is called DIR (nothing if none is)

A base is a Lean toolchain with the packages of a manifest, and what the judge has made from them.
The sections BASE_SECTIONS at the top of config.json describe the frozen base of the season.  A
board whose configuration has "base": NAME is built and judged on the base that the table "bases"
has under this name, with its own version of every one of these sections; all else is common to
all boards.  With --board the values are those that hold for this board.

Lists of objects can be indexed by number (build.packages.0.rev) or mapped with a
field name after '*' (build.packages.*.name prints every name).
"""
import hashlib, json, os, sys

CONFIG = os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.json")
# What a base consists of.  project_dir (the judge's Lake files), modules (the list of its modules) and
# challenge.export are paths below judge/.
BASE_SECTIONS = ("project_dir", "modules", "build", "export", "judging", "base_table", "challenge")


def load(path=CONFIG):
    with open(path, "rb") as f:
        raw = f.read()
    return json.loads(raw.decode("utf-8")), hashlib.sha256(raw).hexdigest()


def for_board(cfg, board=None):
    """The configuration as it holds for a board: that of config.json, with the sections of the base
    of the board.  Without a board, or for a board that names no base, it is cfg itself.  Every
    program that is told the board uses the result, and nothing else, from then on.  A base that lacks
    a section is an error: nothing is ever taken from the other base instead."""
    name = cfg["boards"][board].get("base") if board is not None else None
    if name is None:
        return cfg
    base = cfg.get("bases", {}).get(name)
    if not isinstance(base, dict) or set(base) != set(BASE_SECTIONS):
        raise ValueError("config.json: board %s has the base %s, which must be in \"bases\" with exactly the sections %s"
                         % (board, name, ", ".join(BASE_SECTIONS)))
    return {**cfg, **base}


def board_of(cfg, proof_dir):
    """The board with this proof directory, or None."""
    return next((b for b, v in cfg["boards"].items() if v["proof_dir"] == proof_dir), None)


def lookup(cfg, key):
    values = [cfg]
    for part in key.split("."):
        nxt = []
        for v in values:
            if part == "*" and isinstance(v, list):
                nxt.extend(v)
            elif isinstance(v, list):
                nxt.append(v[int(part)])
            else:
                nxt.append(v[part])
        values = nxt
    return values


def main(argv):
    path, board = CONFIG, None
    if len(argv) >= 2 and argv[0] == "--config":
        path, argv = argv[1], argv[2:]
    if len(argv) >= 2 and argv[0] == "--board":
        board, argv = argv[1], argv[2:]
    cfg, digest = load(path)
    if argv == ["--sha256"]:
        print(digest)
        return 0
    if len(argv) == 2 and argv[0] == "--board-of":
        print(board_of(cfg, argv[1]) or "")
        return 0
    if board is not None and board not in cfg["boards"]:
        sys.stderr.write("cfg.py: no such board: %s\n" % ascii(board))
        return 1
    cfg = for_board(cfg, board)
    if len(argv) != 1:
        sys.stderr.write(__doc__)
        return 2
    try:
        values = lookup(cfg, argv[0])
    except (KeyError, IndexError, ValueError, TypeError):
        sys.stderr.write("cfg.py: no such key: %s\n" % argv[0])
        return 1
    for v in values:
        for item in (v if isinstance(v, list) else [v]):
            if isinstance(item, (dict, list)):
                print(json.dumps(item, sort_keys=True))
            elif isinstance(item, bool):
                print("true" if item else "false")
            else:
                print(item)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
