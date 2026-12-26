"""The minimum improvement of a record (RULES.md, section 7), in whole numbers only.

The two numbers of the rule are in judge/config.json, "minimum_improvement": "thousandths", and
"from", the time from which on the pull requests that are opened fall under it.  A board may have
a "minimum_improvement" of its own, which replaces one or both of them there.  rule_for gives the
rule of a board, and nothing else may read these numbers: judge.py decides with largest_record,
.github/scripts/fltci.py reports what was missing, and site/build.py shows the score to reach on
the page.
"""
import datetime


def rule_for(cfg, board):
    """The rule of a board, {"thousandths", "from"}, from judge/config.json as a dict."""
    return {**cfg["minimum_improvement"], **cfg["boards"][board].get("minimum_improvement", {})}


def read_time(text):
    """A time as GitHub gives it, such as 2026-12-21T10:00:05Z.  Anything else is a ValueError."""
    return datetime.datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ")


def largest_record(rule, current, opened):
    """The largest score that is a new record when the record is 'current', for a pull request that
    was opened at 'opened' (created_at, from the GitHub API).  If that is rule["from"] or later, it
    is the largest n with 1000 * n <= (1000 - thousandths) * current.  If it is earlier, every
    smaller score is a record."""
    if read_time(opened) < read_time(rule["from"]):
        return current - 1
    return (1000 - rule["thousandths"]) * current // 1000


def minimum(rule):
    """The minimum improvement in words: 5 thousandths are "0.5%"."""
    return "%d.%d%%" % divmod(rule["thousandths"], 10)


def percent(part, whole):
    """part / whole in percent, rounded down, so that a gain below the minimum never reads as the
    minimum: three decimals, and more if a small gain needs them for two significant digits."""
    places = 3
    while 0 < 100 * 10 ** places * part < 10 * whole:
        places += 1
    n = 100 * 10 ** places * part // whole
    return "%d.%0*d%%" % (n // 10 ** places, places, n % 10 ** places)
