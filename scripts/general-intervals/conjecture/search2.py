# Main search for counterexamples to Conjecture S on general intervals [x,y].
import itertools, sys, time, json
from collections import defaultdict, Counter
from sconj import *
from sconj2 import *
from sconj3 import *
from sconj3 import _delta

MODE = sys.argv[1]; KMIN = int(sys.argv[2]); KMAX = int(sys.argv[3]); VMAX = int(sys.argv[4])
YMIN = int(sys.argv[5]); YMAX = int(sys.argv[6])
TLIM = float(sys.argv[7]) if len(sys.argv) > 7 else 540
OUT = sys.argv[8] if len(sys.argv) > 8 else None
SUMMAX = int(sys.argv[9]) if len(sys.argv) > 9 else 10**9

def Ws():
    d = int(MODE)
    vals = [v for v in itertools.product(range(VMAX + 1), repeat=d) if any(v)]
    perms = list(itertools.permutations(range(d)))
    for k in range(KMIN, KMAX + 1):
        for W in itertools.combinations_with_replacement(vals, k):
            if sum(sum(v) for v in W) > SUMMAX:
                continue
            if any(all(v[i] == 0 for v in W) for i in range(d)):
                continue  # lower-dimensional
            if any(tuple(sorted(tuple(v[p[i]] for i in range(d)) for v in W)) < tuple(W) for p in perms):
                continue
            yield tuple(W)

class _L:
    pass

def prefilter(W, y):
    L = _L(); L.W = W; L.y = y; L.dim = len(W[0]); L.reals = realizations(W, y)
    if inert_values(L): return False
    M = Mval(L)
    return all(vsum(t, L.dim) not in set(W) for t in M)

def coarsenings(W, ymin, ymax):
    dim = len(W[0])
    ys = set()
    for P in mset_partitions(W):
        if ymin <= len(P) <= ymax and len(P) < len(W):
            ys.add(tuple(sorted(vsum(g, dim) for g in P)))
    return sorted(ys)

t0 = time.time()
cfseen = defaultdict(list)
items = []
nraw = 0; nhyp = 0
for W in Ws():
    for y in coarsenings(W, YMIN, YMAX):
        nraw += 1
        if not prefilter(W, y):
            continue
        I = Interval(W, y)
        if len(I.Z) <= 2:
            continue
        nhyp += 1
        if I.coincidence_free:
            h = wl_hash(I)
            if any(find_iso(J, I) is not None for J in cfseen[h]):
                continue
            cfseen[h].append(I)
        items.append((W, y, I))
    if time.time() - t0 > TLIM * 0.4:
        print("generation time limit hit at W", W); break
print("raw (W,y)", nraw, "satisfying hypotheses (|Z|>2)", nhyp, round(time.time() - t0, 1), flush=True)

# iso classes
hb = defaultdict(list)
for k, (W, y, I) in enumerate(items):
    hb[wl_hash(I)].append(k)
cls = [None] * len(items); ncls = 0
for h, ks in hb.items():
    reps = []
    for k in ks:
        for r in reps:
            if find_iso(items[r][2], items[k][2]) is not None:
                cls[k] = cls[r]; break
        else:
            reps.append(k); cls[k] = ncls; ncls += 1
print("iso classes", ncls, round(time.time() - t0, 1), flush=True)


strong = [hyp_strong(it[2]) for it in items]
byc = defaultdict(list)
for k in range(len(items)):
    byc[cls[k]].append(k)
found = []
def analyse(tag, sprime):
    data = [conj_data2(it[2], 'P', sprime) for it in items]
    npsi = 0; psicls = [None]*len(items)
    for c, ks in byc.items():
        preps = []
        for k in ks:
            for r in preps:
                if conj_equiv(data[r], data[k]):
                    psicls[k] = psicls[r]; break
            else:
                if preps:
                    found.append((tag, '=>', k, preps[0]))
                    print(tag, "=> CANDIDATE iso but no psi:", items[k][:2], "|", items[preps[0]][:2], "strongSF both:", strong[k] and strong[preps[0]], flush=True)
                preps.append(k); psicls[k] = npsi; npsi += 1
    sg = defaultdict(list)
    for k in range(len(items)):
        key = tuple(sorted(d[1].gsig for d in data[k]))
        if all(psicls[k] != psicls[j] for j in sg[key]):
            sg[key].append(k)
    nt = 0
    for key, ks in sg.items():
        for a, b in itertools.combinations(ks, 2):
            if cls[a] != cls[b]:
                nt += 1
                if conj_equiv(data[a], data[b]):
                    found.append((tag, '<=', a, b))
                    print(tag, "<= CANDIDATE psi but not iso:", items[a][:2], "|", items[b][:2], flush=True)
    print(tag, "psi classes", npsi, "iso classes", ncls, "<= pairs tested", nt, round(time.time()-t0,1), flush=True)
analyse("S", False)
analyse("S'", True)
print("SUMMARY: SF intervals (before cf-dedup)", nhyp, "| items kept", len(items), "| iso classes", ncls, "| iso pairs among kept items", sum(len(ks)*(len(ks)-1)//2 for ks in byc.values()), "| S unexplained", sum(1 for f in found if f[0]=="S"), "| S' unexplained", sum(1 for f in found if f[0]=="S'"), flush=True)
bad_rw = [r for r in REWRITE_LOG if not r[5]]
print("items", len(items), "strongSF items", sum(strong), "coincidence items", sum(1 for it in items if not it[2].coincidence_free))
print("rewrites applied", len(REWRITE_LOG), "rewrites NOT iso", len(bad_rw))
for r in bad_rw[:5]: print("  REWRITE NOT ISO", r)
print("P-split but not product", len(SANITY['p_split_not_product']), SANITY['p_split_not_product'][:3])
if OUT:
    with open(OUT, 'w') as f:
        json.dump({'args': sys.argv[1:], 'nraw': nraw, 'nhyp': nhyp, 'ncls': ncls,
                   'found': [(t, d, items[a][:2], items[b][:2]) for (t, d, a, b) in found],
                   'bad_rewrites': [r[:5] for r in bad_rw]}, f)
# abstract (y-split) product but not P-split
diffP = []
for it in items:
    a = len(sconj2.factorize(it[2])); b = len(factorize_P(it[2]))
    if a != b:
        diffP.append((it[0], it[1], a, b))
print("items whose y-split-iso factor count differs from P factor count:", len(diffP))
def iso_split_diag(I):
    for (y1, y2) in sub_mset_splits(I.y):
        common = None
        for R in I.reals:
            c1 = Counter(y1); byv = defaultdict(list)
            for (vv, g) in R: byv[vv].append(g)
            opts = []
            for vv, gs in byv.items():
                k = c1.get(vv, 0)
                opts.append(set(tuple(sorted(sum((list(gs[i]) for i in comb), []))) for comb in itertools.combinations(range(len(gs)), k)))
            here = set(tuple(sorted(sum((list(c) for c in combo), []))) for combo in itertools.product(*opts))
            common = here if common is None else (common & here)
        for W1 in sorted(common or []):
            W2 = msub(I.W, W1)
            if not W1 or not W2: continue
            I1 = Interval(W1, y1); I2 = Interval(W2, y2)
            if len(I1.Z)*len(I2.Z) != len(I.Z) or find_iso(ProdPoset(I1, I2), I) is None: continue
            s1 = set(vsum(t, I.dim) for t in Mval(I1)); s2 = set(vsum(t, I.dim) for t in Mval(I2))
            return (W1, y1, W2, y2, 'P2 ok' if not (s1 & s2) else 'P2 FAILS', 'P3prime ok' if not (_delta(I1) & _delta(I2)) else 'P3prime FAILS', sorted(_delta(I1) & _delta(I2))[:2], len(I.Z))
    return None
diag = []
for it in items:
    if len(sconj2.factorize(it[2])) != len(factorize_P(it[2])):
        diag.append((len(it[2].Z), it[0], it[1], iso_split_diag(it[2])))
diag.sort(key=lambda t: (t[0], len(t[1])))
print("P3prime: remaining differing items", len(diag), Counter((d[3][4], d[3][5]) if d[3] else None for d in diag))
for d in diag[:4]: print("  ", d)

from pc_summary import summary, summary2
summary("search2.py")
summary2("search2.py")
