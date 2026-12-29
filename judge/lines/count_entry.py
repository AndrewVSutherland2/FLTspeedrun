#!/usr/bin/env python3
"""Score of a proof directory on the lines board: one JSON object on standard output.
usage: count_entry.py DIR [-j N] [--tmp DIR] [--timeout SECONDS] [--text DIR] [--rules FILE] [--kinds FILE] [--build-log FILE]
Environment: LEAN_PATH holds the compiled base (the toolchain's library and Mathlib with its
packages); FLTLINES is the counter (default counter/fltlines). No code of DIR is run.
  score      = lines + wide + separators + bys, without the header (module, import) of each file
  tokens     = source tokens by Lean's own reading of the files
  violations = rule violations; the counter stops in a file at the first command with one, and does
               not count the files that import it
  errors     = the counter failed: no result, or not exactly one well-formed result
Exit status 0: counted; 1: violations; 3: an error. Only with status 0 there is a score.
The counter writes the result of a file to a path in a new directory for each file. What it prints
is never read. --text DIR keeps the measured text. --build-log FILE: the output of the build; a warning
linter.ambiguousOpen there is a violation, since the build knows also the namespaces of generated names."""
import argparse, json, os, re, shutil, stat, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
W = os.path.dirname(os.path.abspath(__file__))
PARTS = ('lines', 'wide', 'separators', 'bys')

class Bad(Exception): pass

def entry_files(d):
    files, bad = {}, []
    for p, ds, fs in os.walk(d):
        ds[:] = sorted(x for x in ds if x != '.lake' and not os.path.islink(os.path.join(p, x)))
        for f in sorted(fs):
            q = os.path.join(p, f)
            if not f.endswith('.lean'): continue
            r = os.path.relpath(q, d)[:-5]; m = r.replace('/', '.')
            if os.path.islink(q) or not os.path.isfile(q): bad.append(r + ': not a regular file')
            elif not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*', r): bad.append(r + ': not the name of a module')
            elif any(os.path.exists(os.path.join(b, r + '.olean')) for b in os.environ['LEAN_PATH'].split(':') if b): bad.append(m + ': has the name of a module of the base')
            else: files[m] = q
    return files, bad

def pairs(ps):
    if len({k for k, _ in ps}) != len(ps): raise Bad('a key occurs twice')
    return dict(ps)
def constant(c): raise Bad('number ' + c)

def read_json(d):
    """the one regular file result.json of the directory d, one line with one JSON value"""
    if os.listdir(d) != ['result.json']: raise Bad('not exactly one result')
    p = os.path.join(d, 'result.json'); s = os.lstat(p)
    if not stat.S_ISREG(s.st_mode) or s.st_size > 1 << 24: raise Bad('not a small regular file')
    text = open(p, encoding='utf-8', errors='strict').read()
    if text.count('\n') != 1 or not text.endswith('\n'): raise Bad('not one line')
    try: return json.loads(text, object_pairs_hook=pairs, parse_constant=constant)
    except ValueError: raise Bad('not JSON')

def natural(x): return type(x) is int and 0 <= x < 1 << 40
def check(j, m, code):
    """a result has either a score (status 0) or a violation (status 1)"""
    if type(j) is not dict or j.get('module') != m: raise Bad('not a result for this module')
    if code == 0 and set(j) == {'module', 'score', 'tokens', 'header'}:
        s = j['score']
        if type(s) is dict and set(s) == set(PARTS) and all(natural(x) for x in [*s.values(), j['tokens'], j['header']]) and j['header'] <= j['tokens']: return j
    if code == 1 and set(j) == {'module', 'violations', 'numViolations'}:
        v = j['violations']
        if type(v) is list and v and all(type(x) is str for x in v) and natural(j['numViolations']) and j['numViolations'] >= len(v): return j
    raise Bad('neither a score nor a violation (status %s)' % code)

def call(args, tmp, env, timeout):
    """run the counter with a new result file; return the status and the value in the file"""
    d = tempfile.mkdtemp(prefix='result-', dir=tmp)
    r = subprocess.run([x if x != 'RESULT' else d + '/result.json' for x in args], env=env, stdin=subprocess.DEVNULL,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=timeout)
    try: return r.returncode, read_json(d)
    except Bad as e: raise Bad('%s; status %s %s' % (e, r.returncode, r.stderr[-300:].decode('utf-8', 'replace')))

def schedule(mods, deps, job, j):
    """call job(m) for each module after the modules that it imports have a good result; return the results"""
    res, good, todo, running = {}, set(), set(mods), {}
    with ThreadPoolExecutor(j) as ex:
        while True:
            for m in sorted(todo):
                if len(running) >= j: break
                if good.issuperset(deps[m]): todo.discard(m); running[ex.submit(job, m)] = m
            if not running: return res
            for f in wait(running, return_when=FIRST_COMPLETED)[0]:
                m = running.pop(f); ok, res[m] = f.result()
                if ok: good.add(m)

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('dir'); ap.add_argument('-j', type=int, default=4)
    ap.add_argument('--tmp'); ap.add_argument('--timeout', type=int, default=120); ap.add_argument('--text')
    ap.add_argument('--build-log'); ap.add_argument('--rules', default=W + '/counter/rules.txt'); ap.add_argument('--kinds', default=W + '/counter/kinds.txt')
    a = ap.parse_args(); exe = os.environ.get('FLTLINES', W + '/counter/fltlines'); t0 = time.time()
    violations, errors, counts, n = [], [], [], 0; mods = []
    tmp = tempfile.mkdtemp(prefix='fltlines-', dir=a.tmp); ol = tmp + '/ol'; os.mkdir(ol)
    env = dict(os.environ, LEAN_PATH=os.environ['LEAN_PATH'] + ':' + ol, LEAN_NUM_THREADS='1')
    def job(m):
        try:
            code, j = call([exe, '--result', 'RESULT', '--rules', a.rules, '--kinds', a.kinds, '--olean', ol, *(['--text', a.text] if a.text else []), m, files[m]], tmp, env, a.timeout)
            return code == 0, check(j, m, code)
        except subprocess.TimeoutExpired: return False, {'error': 'takes more than %d s to count' % a.timeout}
        except Exception as e: return False, {'error': '%s: %s' % (type(e).__name__, e)}
    try:
        files, violations = entry_files(a.dir); mods = sorted(files); n = len(violations)
        if not mods: raise Bad('no Lean files')
        if a.build_log:
            k = sum('linter.ambiguousOpen' in l for l in open(a.build_log, encoding='utf-8', errors='replace')); n += k
            if k: violations.append('the build prints %d times the warning linter.ambiguousOpen' % k)
        code, js = call([exe, '--imports', 'RESULT'] + [files[m] for m in mods], tmp, env, 600)
        if code or type(js) is not list or [x.get('file') for x in js] != [files[m] for m in mods]: raise Bad('the imports cannot be read')
        deps = {m: [x for x in j['imports'] if x in files] for m, j in zip(mods, js)}
        res = schedule(mods, deps, job, a.j)
        for m in mods:
            j = res.get(m)
            if j is None: continue
            if 'error' in j: errors.append(m + ': ' + j['error'][:600])
            elif 'violations' in j: violations += [m + ':' + v for v in j['violations']]; n += j['numViolations']
            else: counts.append(j)
        if len(counts) < len(mods) and not violations and not errors: violations.append('import cycle'); n = 1
    except Exception as e: errors.append('%s: %s' % (type(e).__name__, e))
    finally: shutil.rmtree(tmp, ignore_errors=True)
    ok = not violations and not errors and len(counts) == len(mods) > 0
    parts = {k: sum(j['score'][k] for j in counts) for k in PARTS}
    print(json.dumps({'score': sum(parts.values()) if ok else None, 'tokens': sum(j['tokens'] for j in counts) if ok else None,
                      'parts': parts if ok else None, 'headerLines': sum(j['header'] for j in counts) if ok else None,
                      'numViolations': n, 'violations': violations[:200], 'errors': errors[:50],
                      'files': len(mods), 'filesCounted': len(counts), 'seconds': round(time.time() - t0, 1)}))
    return 0 if ok else 3 if errors or not violations else 1
if __name__ == '__main__': sys.exit(main())
