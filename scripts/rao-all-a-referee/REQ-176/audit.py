"""Full concrete audit. Reads only the author's specification data files."""
import argparse
import collections
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path
import pickle
import resource
import time
import local_math as L

SOURCE = Path('../../rao-all-a')  # edited for publication: folder with the author's files (NOTES, cert_types.json.gz)
HERE = Path(__file__).resolve().parent


class DataOnlyUnpickler(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError('Non-data pickle global: ' + module + '.' + name)


def read_pickle(path):
    with path.open('rb') as f:
        return DataOnlyUnpickler(f).load()


def freeze(x):
    return tuple(map(freeze, x)) if isinstance(x, list) else x


def from_parameters(k, f, p):
    if k == 3:
        r, g, h, s = p
        reds = [r, r + g, r + g + h]
        blues = [1, 1, 1]
    else:
        reds, s = p[:-1], p[-1]
        blues = [2, 1] if k == 2 else [3]
    x = L.element(zip(reds, blues), f)
    return x, L.weight(x) + s


def parameters(x, a):
    r = [rc[0] for rc in L.slots(x)]
    s = a - L.weight(x)
    return (r[0], r[1] - r[0], r[2] - r[1], s) if len(r) == 3 else tuple(r) + (s,)


def form_matrix(k):
    if k == 3:
        return ((1,0,0,0),(1,1,0,0),(1,1,1,0),(0,1,0,0),(0,0,1,0),
                (0,1,1,0),(0,0,0,1),(0,1,0,-1),(0,0,1,-1),(0,1,1,-1))
    return tuple(tuple(int(i == j) for i in range(k + 1)) for j in range(k + 1))


def limits(k, cd, cs):
    return (cd,) * (6 if k == 3 else k) + (cs,) * (4 if k == 3 else 1)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def directions(k):
    ws = (3,2,1,0) if k == 3 else (1,) * k + (0,)
    result = []
    for v in itertools.product(range(3), repeat=(4 if k == 3 else k + 1)):
        if not any(v) or math.gcd(*v) != 1:
            continue
        result.append((v, tuple(dot(row, v) for row in form_matrix(k))))
    return sorted(result, key=lambda vd: (dot(ws, vd[0]), sum(vd[0])), reverse=True)


DIRECTIONS = {k: directions(k) for k in (1, 2, 3)}


def ray_for(t, cd, cs):
    k, f, obs = t
    caps = limits(k, cd, cs)
    for v, slopes in DIRECTIONS[k]:
        if all(d == 0 if abs(o) < c else (d >= 0 if o == c else d <= 0)
               for o, c, d in zip(obs, caps, slopes)):
            return v
    return None


def enumerate_box(cd, cs):
    """Record smallest and largest inventory representatives, independently."""
    reps = {}
    points = 0
    for k in (1, 2, 3):
        if k == 3:
            ps = ((r, g, h, s) for r in range(cd + 1) for s in range(3 * cs + cd + 1)
                  for g in range(s + cs + 1) for h in range(s + cs + 1))
        else:
            ranges = [range(1 if k == 1 else 0, cd + 1)] + [range(cd + 1)] * (k - 1) + [range(cs + 1)]
            ps = itertools.product(*ranges)
        for p in ps:
            for f in (0, 1):
                x, a = from_parameters(k, f, p)
                if not L.valid(x, a):
                    continue
                # The supplied enumeration includes the harmless a=0 types.
                t = L.type_of(x, a, cd, cs)
                points += 1
                if t not in reps:
                    reps[t] = [p, p, 1]
                else:
                    lo, hi, count = reps[t]
                    if a < from_parameters(k, f, lo)[1]:
                        lo = p
                    if a > from_parameters(k, f, hi)[1]:
                        hi = p
                    reps[t] = [lo, hi, count + 1]
    return reps, points


def choose_realizations(t, rep, cd, cs):
    lo, hi, count = rep
    k, f, obs = t
    small = from_parameters(k, f, lo)
    ray = ray_for(t, cd, cs)
    if ray is None:
        other = from_parameters(k, f, hi)
        return small, other, None
    ws = (3,2,1,0) if k == 3 else (1,) * k + (0,)
    speed_w = dot(ws, ray)
    speed_a = speed_w + ray[-1]
    steps = max(1, math.ceil((400 - (L.weight(small[0]) if speed_w else small[1])) / (speed_w or speed_a)))
    p = tuple(v + steps * d for v, d in zip(lo, ray))
    far = from_parameters(k, f, p)
    assert L.valid(far[0], far[1]) and L.type_of(far[0], far[1], cd, cs) == t
    assert far[1] != small[1]
    return small, far, ray


def read_data():
    sig = {}
    trans = {}
    for path in sorted((SOURCE / 'sigA2').glob('*.pkl')):
        part = read_pickle(path)
        assert not set(sig).intersection(part), ('duplicate signature keys', path)
        sig.update(part)
    for path in sorted((SOURCE / 'transC').glob('*.pkl')):
        part = read_pickle(path)
        assert not set(trans).intersection(part), ('duplicate transition keys', path)
        trans.update(part)
    with gzip.open(SOURCE / 'cert_types.json.gz', 'rt') as f:
        cert = json.load(f)
    assert cert['format'] == 'b3-rao-type-certificate-v1' and (cert['Cd'], cert['Cs']) == (4, 6)
    coarse_reps = read_pickle(HERE / 'reps_4_6.pkl')
    fine_reps = read_pickle(HERE / 'reps_6_8.pkl')
    assert set(sig) == set(coarse_reps)
    assert set(trans) == set(fine_reps)
    table = {}
    grouped = collections.defaultdict(list)
    for e in cert['entries']:
        t, fs, order = freeze(e['type']), frozenset(map(tuple, e['F'])), tuple(map(tuple, e['order']))
        assert len(fs) == len(e['F'])
        assert t in coarse_reps and not L.near_top(*from_parameters(t[0], t[1], coarse_reps[t][0]))
        assert (t, fs) not in table
        table[t, fs] = order
        grouped[t].append((fs, order))
    return sig, trans, table, grouped


def candidate_masks(data):
    """Compute cover downsets from our concrete candidates, never stored p4."""
    result = {}
    for (i, j), cs in data['candidates'].items():
        for target, other in ((i, j), (j, i)):
            result[other, target] = {
                sum((1 << z) for z, (_, _, cover) in enumerate(data['covers'][target]) if L.leq(cover, c))
                for c in cs}
    return result


def check_orders(t, data, tr, grouped, table, errors, counts, context, check_ii=True):
    if data['signature'] == ('near_top',):
        return
    atom_desc = [row[0] for row in data['atoms']]
    index = {d: i for i, d in enumerate(atom_desc)}
    masks = candidate_masks(data) if check_ii else None
    for fs, order in grouped.get(t, []):
        counts['entry_realizations'] += 1
        if len(order) != len(atom_desc) or set(order) != set(atom_desc) or set(order[:len(fs)]) != fs:
            errors.append({'kind': 'T1', 'context': context, 'type': t, 'F': sorted(fs), 'order': order})
            continue
        previous = []
        for d in order:
            j = index[d]
            witness = {z for i in previous for z, yes in enumerate(data['p3'][i][j]) if yes}
            witness_mask = sum(1 << z for z in witness)
            if check_ii:
                for i in previous:
                    counts['ordered_pair_checks'] += 1
                    for m in masks[i, j]:
                        counts['candidate_downset_checks'] += 1
                        if not m & witness_mask:
                            errors.append({'kind': 'T2', 'context': context, 'type': t, 'F': sorted(fs),
                                           'order': order, 'i': i, 'j': j, 'witness': sorted(witness), 'mask': m})
            child = data['atoms'][j][2]
            a = context['a']
            child_f = frozenset(tr[1][j][3][z] for z in witness)
            child_t = L.type_of(child, a)
            counts['child_links'] += 1
            if L.near_top(child, a):
                counts['near_top_child_links'] += 1
            elif (child_t, child_f) not in table:
                errors.append({'kind': 'T3', 'context': context, 'type': t, 'F': sorted(fs),
                               'order': order, 'child': child, 'child_type': child_t, 'child_F': sorted(child_f)})
            previous.append(j)


def prepare():
    start = time.monotonic()
    summary = {}
    for cd, cs in ((4, 6), (6, 8)):
        reps, points = enumerate_box(cd, cs)
        author = read_pickle(SOURCE / f'types_{cd}_{cs}.pkl')
        assert set(reps) == set(author), (set(reps) - set(author), set(author) - set(reps))
        with (HERE / f'reps_{cd}_{cs}.pkl').open('wb') as f:
            pickle.dump(reps, f)
        counts = collections.Counter()
        manifests = []
        for t in sorted(reps):
            small, other, ray = choose_realizations(t, reps[t], cd, cs)
            counts['types'] += 1
            counts['near_top'] += L.near_top(*small)
            counts['unbounded'] += ray is not None
            counts['bounded'] += ray is None
            counts['different_a'] += small[1] != other[1]
            counts['same_a_only'] += small[1] == other[1]
            counts['far_weight'] += L.weight(other[0]) >= 400
            counts['far_a_only'] += other[1] >= 400 and L.weight(other[0]) < 400
            manifests.append({'type': t, 'small': small, 'other': other, 'ray': ray,
                              'box_point_count': reps[t][2]})
        summary[f'{cd}_{cs}'] = dict(counts, box_points=points)
        with gzip.open(HERE / f'realizations_{cd}_{cs}.json.gz', 'wt') as f:
            json.dump(manifests, f)
        print(cd, cs, summary[f'{cd}_{cs}'], flush=True)
    paths = [SOURCE / 'NOTES.md', SOURCE / 'cert_types.json.gz', SOURCE / 'types_4_6.pkl', SOURCE / 'types_6_8.pkl']
    paths += sorted((SOURCE / 'sigA2').glob('*.pkl')) + sorted((SOURCE / 'transC').glob('*.pkl'))
    summary['inputs_sha256'] = {str(p.relative_to(SOURCE)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    summary['seconds'] = time.monotonic() - start
    (HERE / 'preparation.json').write_text(json.dumps(summary, indent=2))


def audit(level, start, stop):
    begin = time.monotonic()
    cd, cs = (4, 6) if level == 'coarse' else (6, 8)
    reps = read_pickle(HERE / f'reps_{cd}_{cs}.pkl')
    sig, trans, table, grouped = read_data()
    types = sorted(reps)[start:stop]
    errors = []
    counts = collections.Counter()
    ranges = collections.defaultdict(list)
    for num, t in enumerate(types):
        small, other, ray = choose_realizations(t, reps[t], cd, cs)
        pair_sigs, pair_tr = [], []
        for label, (x, a) in [('small', small), ('other', other)]:
            coarse = L.type_of(x, a)
            data = L.local_data(x, a)
            tr = L.transition(x, a, data)
            counts['realizations'] += 1
            ranges[label + '_a'].append(a)
            ranges[label + '_weight'].append(L.weight(x))
            context = {'level': level, 'type_index': start + num, 'realization': label, 'x': x, 'a': a}
            if data['signature'] != sig[coarse]:
                errors.append({'kind': 'signature', 'context': context, 'type': t,
                               'expected': sig[coarse], 'actual': data['signature']})
            if level == 'fine' and tr != trans[t]:
                errors.append({'kind': 'transition', 'context': context, 'type': t,
                               'expected': trans[t], 'actual': tr})
            pair_sigs.append(data['signature'])
            pair_tr.append(tr)
            # Check every entry on both selected coarse realizations; and
            # closure for every fine-type realization, including all refinements.
            check_orders(coarse, data, tr, grouped, table, errors, counts, context,
                         check_ii=(level == 'coarse'))
        if pair_sigs[0] != pair_sigs[1]:
            errors.append({'kind': 'signature_pair', 'type': t, 'small': small, 'other': other,
                           'actual': pair_sigs})
        if level == 'fine' and pair_tr[0] != pair_tr[1]:
            errors.append({'kind': 'transition_pair', 'type': t, 'small': small, 'other': other,
                           'actual': pair_tr})
        counts['types'] += 1
        counts['unbounded_types'] += ray is not None
        counts['bounded_types'] += ray is None
        counts['distinct_realizations'] += 1 + (small != other)
        counts['different_a_types'] += small[1] != other[1]
        if (num + 1) % 100 == 0:
            print(level, start + num + 1, 'errors', len(errors), 'seconds', round(time.monotonic()-begin, 1), flush=True)
    # Independent finite root check; saturation proves the rest.
    for a in range(1, 19):
        x = L.element([(0, 1)] * 3, 0)
        if not L.near_top(x, a) and (L.type_of(x, a), frozenset()) not in table:
            errors.append({'kind': 'T4', 'a': a})
    result = {'level': level, 'start': start, 'stop': start + len(types), 'counts': dict(counts),
              'ranges': {k: [min(v), max(v)] for k, v in ranges.items()},
              'mismatch_count': len(errors), 'mismatches': errors,
              'seconds': time.monotonic()-begin, 'maxrss_bytes': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    path = HERE / f'result_{level}_{start:05d}_{start+len(types):05d}.json'
    path.write_text(json.dumps(result, indent=2))
    print(json.dumps({k:v for k,v in result.items() if k != 'mismatches'}), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('mode', choices=['prepare', 'coarse', 'fine'])
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    args = p.parse_args()
    if args.mode == 'prepare':
        prepare()
    else:
        audit(args.mode, args.start, args.stop)
