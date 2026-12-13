"""Require complete disjoint coverage and successful independent replay."""
import collections
import gzip
import hashlib
import json
from pathlib import Path
from run import inventory,HERE


def main():
    reps,unbounded = inventory()
    types = [t for t in sorted(reps) if t in unbounded and reps[t][0][-1]+t[1]+t[0]-1>2]
    intervals = [(0,1600),(1600,3200),(3200,4800),(4800,6354)]
    counts = collections.Counter()
    rows,seen = [],[]
    for start,stop in intervals:
        label = f'unbounded_{start:05d}_{stop:05d}'
        result = json.loads((HERE/f'result_{label}.json').read_text())
        assert (result['start'],result['stop'],result['inventory_size'])==(start,stop,6354)
        assert len(result['results'])==stop-start
        assert all(r['status']=='proved' for r in result['results'])
        queries = 0
        with gzip.open(HERE/f'queries_{label}.jsonl.gz','rt') as f:
            for idx,line in enumerate(f,start):
                q = json.loads(line)
                expected = json.loads(json.dumps(types[idx]))
                assert q['type']==result['results'][idx-start]['type']==expected
                assert result['results'][idx-start]['index']==idx
                qs = q['queries']
                assert len(qs)==len({(rel,tuple(row)) for rel,row,ans in qs})
                stats = result['results'][idx-start]['stats']
                assert len(qs)==stats.get('constant_queries',0)+stats.get('nonconstant_queries',0)
                queries+=len(qs)
                seen.append(idx)
        generated = json.loads((HERE/f'certified_{label}.json').read_text())
        replayed = json.loads((HERE/f'verified_{label}.json').read_text())
        for r in (generated,replayed):
            assert r['types']==stop-start and r['queries']==queries
        assert generated['refutations']==replayed['refutations']
        counts.update(result['totals'])
        counts['certified_unique_queries']+=queries
        counts['verified_refutations']+=replayed['refutations']
        rows.append(dict(start=start,stop=stop,types=stop-start,queries=queries,
                         refutations=replayed['refutations'],symbolic_seconds=result['seconds'],
                         certificate_seconds=generated['seconds'],replay_seconds=replayed['seconds'],
                         maxrss_bytes=max(r['maxrss_bytes'] for r in (result,generated,replayed))))
    assert seen==list(range(6354))
    assert counts['proved']==6354
    assert not any(counts[k] for k in ('undecided','mismatch','error'))
    assert counts['comparisons']==counts['cache_hits']+counts['certified_unique_queries']
    inv = json.loads((HERE/'inventory_validation.json').read_text())
    root = HERE.parent.parent
    for name,sha in inv['input_sha256'].items():
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==sha,name
    result = {'counts':dict(counts),'batches':rows,'inventory':inv['counts'],
              'input_files_changed_during_run':[],
              'max_batch_seconds':max(r['symbolic_seconds'] for r in rows),
              'symbolic_total_seconds':sum(r['symbolic_seconds'] for r in rows),
              'peak_process_rss_bytes':max(r['maxrss_bytes'] for r in rows)}
    (HERE/'summary.json').write_text(json.dumps(result,indent=2))
    files = sorted(p for p in HERE.iterdir() if p.is_file() and p.suffix in ('.py','.json','.gz'))
    manifest = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files if p.name!='artifact_hashes.json'}
    (HERE/'artifact_hashes.json').write_text(json.dumps(manifest,indent=2))
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
