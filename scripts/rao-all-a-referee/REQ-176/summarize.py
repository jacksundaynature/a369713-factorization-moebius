"""Verify exhaustive batch coverage and unchanged inputs; aggregate evidence."""
import collections
import hashlib
import json
from audit import HERE, SOURCE


summary = {}
for level, size in (('coarse', 12450), ('fine', 39642)):
    files = sorted(HERE.glob(f'result_{level}_*.json'))
    reports = [json.loads(p.read_text()) for p in files]
    counts = collections.Counter()
    ranges = collections.defaultdict(list)
    next_index = 0
    for report in reports:
        assert report['start'] == next_index, (level, next_index, report['start'])
        next_index = report['stop']
        counts.update(report['counts'])
        for key, bounds in report['ranges'].items():
            ranges[key] += bounds
    assert next_index == size, (level, next_index, size)
    assert counts['types'] == size and counts['realizations'] == 2 * size
    assert counts['distinct_realizations'] == size + counts['unbounded_types']
    assert all(r['mismatch_count'] == len(r['mismatches']) for r in reports)
    summary[level] = {'counts': dict(counts),
                      'ranges': {k:[min(v),max(v)] for k,v in ranges.items()},
                      'mismatches': sum(r['mismatch_count'] for r in reports),
                      'total_seconds': sum(r['seconds'] for r in reports),
                      'largest_batch_seconds': max(r['seconds'] for r in reports),
                      'peak_rss_bytes': max(r['maxrss_bytes'] for r in reports),
                      'batch_files': [p.name for p in files]}
prep = json.loads((HERE / 'preparation.json').read_text())
changed = []
for rel, digest in prep['inputs_sha256'].items():
    if hashlib.sha256((SOURCE / rel).read_bytes()).hexdigest() != digest:
        changed.append(rel)
summary['input_files_changed'] = changed
assert not changed
summary['classification'] = json.loads((HERE / 'realization_classification.json').read_text())
summary['distinct_coverage'] = json.loads((HERE / 'distinct_coverage.json').read_text())
for level, key in (('coarse', '4_6'), ('fine', '6_8')):
    distinct = summary['distinct_coverage'][key]
    assert summary[level]['counts']['entry_realizations'] == 2 * distinct['small_rooted_state_evaluations']
    assert summary[level]['counts']['child_links'] == 2 * distinct['small_child_links']
(HERE / 'summary.json').write_text(json.dumps(summary, indent=2))
print(json.dumps(summary, indent=2))
