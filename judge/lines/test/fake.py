#!/usr/bin/env python3
"""Layer 4 alone: count_entry.py with counters that lie. usage: LEAN_PATH=/ python3 judge/lines/test/fake.py
Each fake counter answers the call for the imports correctly and then does what its name says."""
import json, os, stat, subprocess, sys, shutil
T = os.path.dirname(os.path.abspath(__file__)); G = os.path.dirname(T); D = T + '/fake'; sys.dont_write_bytecode = True
good = dict(module='FLT', score=dict(lines=5, wide=0, separators=0, bys=0), tokens=20, header=1); viol = dict(module='FLT', violations=['1: x'], numViolations=1)
def S(**k): return dict(good, score=dict(good['score'], **k))
cases = {      # name: (python code with W = write text to the result file, wanted exit status)
 'good': ('W(J(good))', 0), 'violation': ('W(J(viol)); sys.exit(1)', 1),
 'only prints the result': ('print(J(good))', 3), 'nothing, status 0': ('', 3), 'nothing, status 1': ('sys.exit(1)', 3),
 'score with status 1': ('W(J(good)); sys.exit(1)', 3), 'violation with status 0': ('W(J(viol))', 3), 'score with status 9': ('W(J(good)); sys.exit(9)', 3),
 'killed after the result': ('W(J(good)); os.kill(os.getpid(), 9)', 3),
 'score and violation': ('W(J(dict(good, **viol)))', 3), 'neither': ('W(J(dict(module="FLT")))', 3), 'no violation listed': ('W(J(dict(viol, violations=[], numViolations=0))); sys.exit(1)', 3),
 'two results in the file': ('W(J(good) + "\\n" + J(good))', 3), 'second file': ('W(J(good)); open(os.path.dirname(R) + "/result2.json", "w").write("x")', 3),
 'other module': ('W(J(dict(good, module="X")))', 3), 'no line end': ('open(R, "w").write(J(good))', 3), 'empty file': ('open(R, "w").write("")', 3), 'list': ('W("[]")', 3),
 'negative': ('W(J(S(lines=-5)))', 3), 'float': ('W(J(S(lines=0.5)))', 3), 'true': ('W(J(S(lines=True)))', 3), 'text': ('W(J(S(lines="5")))', 3), 'NaN': ('W(J(S(lines=float("nan"))))', 3), 'null': ('W(J(S(lines=None)))', 3),
 'part missing': ('g = S(); del g["score"]["bys"]; W(J(g))', 3), 'part added': ('W(J(S(x=1)))', 3), 'key twice': ('W(J(good)[:-1] + ", \\"tokens\\": 1}")', 3), 'no tokens': ('g = S(); del g["tokens"]; W(J(g))', 3),
 'symbolic link': ('p = os.path.dirname(os.path.dirname(R)) + "/x"; open(p, "w").write(J(good) + "\\n"); os.symlink(p, R)', 3), 'directory': ('os.mkdir(R)', 3), 'not UTF-8': ('open(R, "wb").write(b"\\xff\\n")', 3), 'too slow': ('import time; time.sleep(30)', 3),
}
shutil.rmtree(D, ignore_errors=True); os.makedirs(D + '/e'); open(D + '/e/FLT.lean', 'w').write('theorem a : 1 = 1 := rfl\n'); bad = 0
for n, (code, want) in cases.items():
    exe = D + '/counter'
    open(exe, 'w').write('#!/usr/bin/env python3\nimport json, os, sys\nJ = json.dumps; good = %r; viol = %r\ndef S(**k): return dict(good, score=dict(good["score"], **k))\na = sys.argv[1:]\n'
        'if a[0] == "--imports": open(a[1], "w").write(J([dict(file=f, bad=False, imports=["Init"]) for f in a[2:]]) + "\\n"); sys.exit(0)\nR = a[1]\ndef W(s): open(R, "w").write(s + "\\n")\n%s\n' % (good, viol, code)); os.chmod(exe, 0o755)
    r = subprocess.run([sys.executable, G + '/count_entry.py', D + '/e', '--timeout', '3', '--tmp', D], capture_output=True, text=True, env=dict(os.environ, FLTLINES=exe))
    j = json.loads(r.stdout); ok = r.returncode == want and (j['score'] is not None) == (want == 0); bad += not ok
    print('%-26s status %d  score %-5s %s %s' % (n, r.returncode, j['score'], (j['errors'] + j['violations'])[:1], '' if ok else 'UNEXPECTED'))
shutil.rmtree(D); print(len(cases), 'cases, unexpected:', bad); sys.exit(bad > 0)
