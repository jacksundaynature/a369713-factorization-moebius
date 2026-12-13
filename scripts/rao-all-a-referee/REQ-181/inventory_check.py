"""Validate coverage classes, raw data continuity, and source identities."""
import collections
import gzip
import hashlib
import json
from pathlib import Path
from run import inventory,PREVIOUS,DATA,HERE,read,freeze
from exact import Oracle,form_matrix


def main():
    reps,unbounded = inventory()
    assert set(reps)==set(read(DATA/'types_4_6.pkl'))
    with gzip.open(PREVIOUS/'realizations_4_6.json.gz','rt') as f:
        manifest = {freeze(e['type']):e for e in json.load(f)}
    counts = collections.Counter()
    dims = collections.Counter()
    for t in sorted(reps):
        o = Oracle(t,reps[t][0])
        near = reps[t][0][-1]+t[1]+t[0]-1 <= 2
        counts['all_types']+=1
        counts['near_top' if near else 'non_near_top']+=1
        if t not in unbounded:
            assert o.dimension==0
            counts['unique']+=1
            counts['unique_near' if near else 'unique_non_near']+=1
        else:
            ray = manifest[t]['ray']
            assert all(type(v) is int and v>=0 for v in ray) and any(ray)
            assert all(sum(a*v for a,v in zip(row[:-1],ray))>=0 for row in o.raw_rows)
            counts['unbounded']+=1
            counts['unbounded_near' if near else 'unbounded_non_near']+=1
            if not near:
                dims[o.dimension]+=1
    previous = json.loads((PREVIOUS/'preparation.json').read_text())['inputs_sha256']
    continuity = {}
    hashes = {}
    for name,expected in previous.items():
        actual = hashlib.sha256((DATA/name).read_bytes()).hexdigest()
        continuity[name] = actual==expected
        hashes[str((DATA/name).relative_to(HERE.parent.parent))] = actual
    assert all(equal for name,equal in continuity.items() if name!='NOTES.md')
    for name in ('local_math.py','reps_4_6.pkl','reps_6_8.pkl','realizations_4_6.json.gz',
                 'summary.json','preparation.json','realization_classification.json'):
        path = PREVIOUS/name
        hashes[str(path.relative_to(HERE.parent.parent))] = hashlib.sha256(path.read_bytes()).hexdigest()
    assert (HERE/'concrete176.py').read_bytes()==(PREVIOUS/'local_math.py').read_bytes()
    result = {'counts':dict(counts),'unbounded_non_near_dimensions':dict(dims),
              'unchanged_since_REQ176':continuity,'input_sha256':hashes}
    (HERE/'inventory_validation.json').write_text(json.dumps(result,indent=2))
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
