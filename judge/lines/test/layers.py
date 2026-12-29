#!/usr/bin/env python3
"""Test of each layer of the counter alone, against programs that run code when they are elaborated.
usage: python3 judge/lines/local.py --env python3 judge/lines/test/layers.py     (builds 6 changed counters in test/build, 1 minute)
The variants are made from counter/FltLines.lean by removing layers; the released counter has no switch
for them. The marker file /tmp/flt-lines-code-ran shows that code of the example ran."""
import json, os, shutil, subprocess, sys, tempfile
T = os.path.dirname(os.path.abspath(__file__)); G = os.path.dirname(T); sys.dont_write_bytecode = True
SRC = open(G + '/counter/FltLines.lean').read(); MARK = '/tmp/flt-lines-code-ran'
CUT = {
 0: [('  found := { found with bad }\n  if stop found then return (.error (list found), found)\n', ''),
     ("""        else throw <| IO.userError s!"scanner and parser disagree at {at' x ""}"\n""", ''), ("    if !a.census then throw <| IO.userError s!\"scanner and parser disagree at {at' s.start \"\"}\"\n", '    if s.stop < s.start then return (.error #[], found)\n')],
 2: [('    if let some act := scopeEffect? cmd then\n', '''    let inner := if cmd.isOfKind ``Parser.Command.in then cmd[2] else cmd
    if let some act := (if (scopeEffect? inner).isSome then some (Command.elabCommandTopLevel cmd) else none) then\n''')],
 3: [('  restrictMetaIfRequested (meta.restrict.set {} true)\n  unless ← isMetaRestricted do throw <| IO.userError "meta.restrict is not on"\n', '')],
 1: [('    if stop found then return (.error (list found), found)\n    if Parser.isTerminalCommand cmd then break\n', '    found := {}\n    if Parser.isTerminalCommand cmd then break\n')],
}
def build(name, off):
    d = T + '/build/' + name; os.makedirs(d, exist_ok=True); s = SRC
    for n in off:
        for a, b in CUT[n]:
            if s.count(a) != 1: sys.exit('layer %d: anchor found %d times' % (n, s.count(a)))
            s = s.replace(a, b)
    open(d + '/FltLines.lean', 'w').write(s); shutil.copy(G + '/counter/build.sh', d)
    r = subprocess.run(['bash', d + '/build.sh'], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout + r.stderr)
    return d + '/fltlines'
def run(exe, ex):
    f = T + '/ex/' + ex + '/FLT.lean'; d = tempfile.mkdtemp(dir=T); env = dict(os.environ, LEAN_NUM_THREADS='1')
    if os.path.exists(MARK): os.remove(MARK)
    r = subprocess.run([exe, '--result', d + '/r.json', '--rules', G + '/counter/rules.txt', '--kinds', G + '/counter/kinds.txt', 'FLT', f], capture_output=True, text=True, env=env)
    ran = os.path.exists(MARK); res = open(d + '/r.json').read().strip() if os.path.exists(d + '/r.json') else None; shutil.rmtree(d)
    if ran: os.remove(MARK)
    c = subprocess.run([sys.executable, G + '/count_entry.py', T + '/ex/' + ex, '-j', '1', '--tmp', T], capture_output=True, text=True, env=dict(env, FLTLINES=exe))
    if os.path.exists(MARK): os.remove(MARK)
    j = json.loads(c.stdout)
    return dict(ran=ran, status=r.returncode, stdout='forged' if '"score"' in r.stdout else 'empty' if not r.stdout else r.stdout[:80], result=res and res[:230],
                count_entry=(c.returncode, j['score'], (j['violations'] + j['errors'])[:1]))
names = {'all layers': [], 'no layer': [0, 1, 2, 3], 'only layer 0': [1, 2, 3], 'only layer 1': [0, 2, 3], 'only layer 2': [0, 1, 3], 'only layer 3': [0, 1, 2]}
bad = 0
for n, off in names.items():
    exe = build(n.replace(' ', '_'), off)
    for ex in ('h2_in_exec', 'i1_forge_code', 'i2_eval_code', 'i3_runtac_code', 'i4_elab_code'):
        r = run(exe, ex); print('%-13s %-16s code ran: %-5s  stdout: %s\n    result %s\n    count_entry %s' % (n, ex, r['ran'], r['stdout'], r['result'], r['count_entry']), flush=True)
        want = n == 'no layer' or (n == 'only layer 0' and ex != 'i1_forge_code')     # layer 0 concerns only the hidden comment
        if r['ran'] != want or r['count_entry'][1] == 1: bad += 1; print('    UNEXPECTED')
    os.remove(exe)
shutil.rmtree(T + '/build')
print('unexpected:', bad); sys.exit(bad > 0)
