#!/usr/bin/env python3
"""Breakdowns of the enumeration output.  Usage: python3 stats.py out/mine-5.json ... """
import sys, json
from collections import Counter

def shape_label(R):
    shapes = sorted({tuple(sorted((len(c) for c in H), reverse=True)) for H in R})
    return "+".join("(" + ",".join(map(str, s)) + ")" for s in shapes)

tot = Counter(); nvi = Counter()
by_shape = Counter(); by_shape_nvi = Counter()
by_nR = Counter(); by_F3 = Counter()
for fn in sys.argv[1:]:
    data = json.load(open(fn))
    n = data["n"]
    for o in data["types"]:
        tot[n] += 1
        v = not o["vi"]
        nvi[n] += v
        s = shape_label(o["R"])
        by_shape[s] += 1; by_shape_nvi[s] += v
        by_nR[(n, len(o["R"]))] += 1
        by_F3[(n, len(o["F3"]))] += 1
print("|W| types nonVI")
for n in sorted(tot):
    print(n, tot[n], nvi[n])
print("TOTAL", sum(tot.values()), sum(nvi.values()))
print("shape-set types nonVI")
for s in sorted(by_shape):
    print(s, by_shape[s], by_shape_nvi[s])
print("(|W|, #realizations) -> types")
for k in sorted(by_nR):
    print(k, by_nR[k])
print("(|W|, #nonsingleton rank-3 fibres) -> types")
for k in sorted(by_F3):
    print(k, by_F3[k])
