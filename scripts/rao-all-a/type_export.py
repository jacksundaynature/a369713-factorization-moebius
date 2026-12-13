"""Expand the finite-type certificate (cert_types.pkl) into a concrete RAO certificate of S_{a,3}
(rao_cert format), to be checked by the independent verifier verify_cert.py.
Usage: python3 type_export.py a  -> writes tcert_{a}.json"""
import sys, json, pickle
import smodel, gen, sym, cfg
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
C = pickle.load(open(cfg.CERT, 'rb')); table = C['table']; Cd, Cs = C['Cd'], C['Cs']
def enc(x): return [[list(b) for b in x[0]], x[1]]
def lt(x, y): return x != y and smodel.leq(x, y)
bot = smodel.D(0, 0, 0)
used = set(); out = []; seen = set(); stack = [(bot, frozenset())]; miss = 0
while stack:
    x, F = stack.pop()
    if (x, F) in seen: continue
    seen.add((x, F))
    ctx = gen.ctx_of(x, a)
    if ctx[3] + ctx[2] + len(ctx[0]) - 1 <= 0: continue            # x = top
    atoms = gen.moves(ctx, gen.base_rel(ctx))
    el = {d: gen.to_smodel(vb, f) for d, r, vb, f in atoms}
    if ctx[3] + ctx[2] + len(ctx[0]) - 1 <= 2:
        o = sorted(z for z in el.values() if z in F) + sorted(z for z in el.values() if z not in F)
    else:
        tau = sym.pattern_of(len(ctx[0]), ctx[2], ctx[0], ctx[3], Cd, Cs)
        Fd = frozenset(d for d, z in el.items() if z in F)
        assert set(el[d] for d in Fd) == set(F)
        o = [el[d] for d in table[(tau, Fd)]]
        used.add((tau, Fd))
    out.append({'x': enc(x), 'F': sorted(enc(t) for t in F), 'order': [enc(t) for t in o]})
    for j, aj in enumerate(o):
        cj = gen.ctx_of(aj, a)
        covj = [gen.to_smodel(vb, f) for d, r, vb, f in gen.moves(cj, gen.base_rel(cj))]
        stack.append((aj, frozenset(z for z in covj if any(lt(o[i], z) for i in range(j)))))
json.dump({'a': a, 'bottom': enc(bot), 'top': enc(smodel.U(a)), 'states': out}, open('tcert%s_%d.json' % (cfg.TAG, a), 'w'))
print('a', a, 'states', len(out))
import os
if os.environ.get('USEDOUT'): pickle.dump(used, open(os.environ['USEDOUT'], 'wb'))
