"""A direct boundary calculation, using no critical chains or path cycles."""
import collections
import json
import math
import resource
import time
from independent_check import Poset, shapes, rank_mod, add, boundary, HERE


def check_kernel(mu):
    start = time.monotonic()
    m, k = sum(mu), len(mu)
    units = [1 << (4 * i) for i in range(k + 2)]
    x, y = units[-2:]
    ordinary = [units[i] for i, a in enumerate(mu) for _ in range(a)]
    P = Poset(ordinary + [x, y])
    Q = Poset(ordinary + [x, x])
    tau = [P.ids[tuple(sorted(b + ((b // x) % 16 - (b // y) % 16) * (y - x) for b in p))] for p in P.parts]
    image = [Q.ids[tuple(sorted(b + (b // y) % 16 * (x - y) for b in p))] for p in P.parts]
    bits = max(1, (len(P.parts) - 1).bit_length())
    mask = (1 << bits) - 1

    def encode(c):
        num = 0
        for v in c:
            num = (num << bits) | v
        return num

    def decode(num):
        out = []
        for _ in range(m):
            out.append(num & mask)
            num >>= bits
        return tuple(reversed(out))

    def orbit(c):
        return min(c, tuple(tau[v] for v in c))

    refs, rowids, cols = {}, {}, []
    ycols, yrows = [], {}
    ny = 0
    for c in P.chains():
        if orbit(c) != c:
            continue
        ny += 1
        bd = {}
        if m <= 4:
            for f, s in boundary(c):
                r = yrows.setdefault(orbit(f), len(yrows))
                add(bd, r, s)
            ycols.append(bd)
        key = encode(tuple(image[v] for v in c))
        if key not in refs:
            refs[key] = encode(c)
            continue
        ref = decode(refs[key])
        diff = {}
        for face, sign in boundary(c):
            row = rowids.setdefault(orbit(face), len(rowids))
            add(diff, row, sign)
        for face, sign in boundary(ref):
            row = rowids.setdefault(orbit(face), len(rowids))
            add(diff, row, -sign)
        cols.append(diff)
    assert len(refs) == Q.count()
    assert len(cols) == ny - len(refs)
    rank, pivrows, pivcols = rank_mod(cols, 1000003)
    assert rank == len(cols)
    expected = json.loads((HERE / ('certificate_' + '_'.join(map(str, mu)) + '.json')).read_text())['result']
    result = dict(mu=mu, Y_top=ny, Z_top=len(refs), K_top=len(cols), boundary_rank=rank)
    assert result['K_top'] == expected['Y_top'] - expected['Z_top']
    if m <= 4:
        brank, _, _ = rank_mod(ycols, 1000003)
        assert ny - brank == expected['rank']
        result['Y_top_nullity_mod_p'] = ny - brank
    result.update(seconds=round(time.monotonic() - start, 3),
                  peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    tag = '_'.join(map(str, mu))
    (HERE / ('kernel_' + tag + '.json')).write_text(json.dumps(dict(result=result, columns=cols, rows=pivrows, pivot_columns=pivcols), separators=(',', ':')))
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    for mass in range(1, 7):
        for mu in shapes(mass):
            check_kernel(mu)
