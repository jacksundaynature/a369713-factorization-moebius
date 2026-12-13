"""Enumerate realizable patterns (sym.pattern_of) at level (Cd, Cs) with a representative each.

Box Lemma (NOTES section 7): every pattern of a state (x, a), x in S_a, is realized by a state with
  D: r0 <= Cd, s <= 3*Cs + Cd, g, h <= s + Cs;    J: r0, r1 <= Cd, s <= Cs;    U: 1 <= r0 <= Cd, s <= Cs.
States must lie in S_a: D with two slots of value 1 is excluded; U needs r0 >= 1.
Representative = lexicographically smallest (s, g, h, r0) point (D) realizing the pattern.
"""
import sys, pickle, sym

def enum(Cd, Cs, box=1):
    reps = {}
    def add(k, fx, r, s):
        p = sym.pattern_of(k, fx, r, s, Cd, Cs)
        if p not in reps: reps[p] = (list(r), s)
    for fx in (0, 1):
        for s in range(box*(3*Cs + Cd) + 1):
            for g in range(s + box*Cs + 1):
                for h in range(s + box*Cs + 1):
                    for r0 in range(box*Cd + 1):
                        r = [r0, r0 + g, r0 + g + h]
                        if sum(1 for v in r if v == 1) >= 2: continue
                        add(3, fx, r, s)
        for s in range(box*Cs + 1):
            for r0 in range(box*Cd + 1):
                for r1 in range(box*Cd + 1):
                    add(2, fx, [r0, r1], s)
                if r0 >= 1: add(1, fx, [r0], s)
    return reps

if __name__ == '__main__':
    import cfg
    Cd, Cs = int(sys.argv[1]), int(sys.argv[2])
    reps = enum(Cd, Cs, cfg.BOX)
    from collections import Counter
    print('Cd', Cd, 'Cs', Cs, 'types', len(reps), Counter((p[0], p[1]) for p in reps))
    pickle.dump(reps, open(cfg.types_file(Cd, Cs), 'wb'))
