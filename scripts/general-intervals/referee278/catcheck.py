#!/usr/bin/env python3
"""Referee REF278: supplementary check of the author's finite verification lemma.
Reads ONLY the (w, y) lists of the catalogue witnesses from the given JSON files
(treated as untrusted input data) and recomputes everything with r4.py:
validity, value-injectivity, isomorphism classes (own backtracking test) and,
for non-value-injective intervals, local gluings verified directly against
Definition 1.2 (a)(b)(c).
Usage: python3 catcheck.py enum-5.json enum-6.json ...
"""
import sys, json, time
from collections import Counter, defaultdict
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from r4 import interval_of, invariant, isomorphic, find_gluing

def main(paths):
    t0 = time.time(); recs = []
    for path in paths:
        d = json.load(open(path))
        for r in d['records']:
            w = tuple(int(v) for v in r['w']); y = tuple(int(v) for v in r['y'])
            recs.append((w, y))
    print('witnesses read', len(recs), 'distinct', len(set(recs)))
    classes = []; buckets = defaultdict(list); st = Counter()
    for w, y in recs:
        P = interval_of(w, y)
        if P is None: st['invalid'] += 1; continue
        st['valid'] += 1; st['noninj'] += (not P.injective)
        inv = invariant(P); found = None
        for c in buckets[inv]:
            if isomorphic(P, c['P']): found = c; break
        if found is None:
            found = dict(P=P, inj=set(), nset=set(), reps=[], rhos=set())
            classes.append(found); buckets[inv].append(found)
        found['inj'].add(P.injective); found['nset'].add(len(w)); found['rhos'].add(len(P.reals))
        if not P.injective:
            hit = False
            for R in found['reps']:
                st['glue_tests'] += 1
                res = find_gluing(P, R)
                if isinstance(res, str): st['verify_fail'] += 1
                if isinstance(res, dict): hit = True; st['glue_found'] += 1; break
            if not hit: found['reps'].append(P)
    nonvi = [c for c in classes if False in c['inj']]
    print('valid', st['valid'], 'invalid', st['invalid'], 'noninjective', st['noninj'])
    print('isomorphism classes', len(classes), 'noninjective classes', len(nonvi),
          'value-injective classes', len(classes) - len(nonvi))
    print('classes mixing VI and non-VI', sum(1 for c in classes if len(c['inj']) > 1))
    print('noninjective classes by |W|', dict(Counter(min(c['nset']) for c in nonvi)),
          'with nonconstant |W|', sum(1 for c in nonvi if len(c['nset']) > 1))
    print('gluing tests', st['glue_tests'], 'found and verified', st['glue_found'], 'verify failures', st['verify_fail'])
    print('noninjective classes by number of local-gluing components', dict(Counter(len(c['reps']) for c in nonvi)))
    print('realization-count distribution over classes', dict(Counter(max(c['rhos']) for c in classes)))
    print('elapsed %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main(sys.argv[1:])
