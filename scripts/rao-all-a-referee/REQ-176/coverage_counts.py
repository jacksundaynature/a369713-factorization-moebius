"""Count distinct selected states, without counting unique realizations twice."""
import collections
import gzip
import json
from audit import HERE, SOURCE, freeze
from local_math import type_of

with gzip.open(SOURCE / 'cert_types.json.gz', 'rt') as f:
    cert = json.load(f)
orders = collections.defaultdict(list)
for entry in cert['entries']:
    orders[freeze(entry['type'])].append(entry['order'])
result = {}
for cd, cs in ((4, 6), (6, 8)):
    with gzip.open(HERE / f'realizations_{cd}_{cs}.json.gz', 'rt') as f:
        realizations = json.load(f)
    counts = collections.Counter()
    for realization in realizations:
        x, a = realization['small']
        t = type_of(freeze(x), a)
        os = orders.get(t, [])
        multiplicity = 1 + (realization['ray'] is not None)
        counts['distinct_rooted_state_evaluations'] += len(os) * multiplicity
        counts['distinct_child_link_checks'] += sum(map(len, os)) * multiplicity
        counts['small_rooted_state_evaluations'] += len(os)
        counts['far_rooted_state_evaluations'] += len(os) * (realization['ray'] is not None)
        counts['small_child_links'] += sum(map(len, os))
    result[f'{cd}_{cs}'] = dict(counts)
(HERE / 'distinct_coverage.json').write_text(json.dumps(result, indent=2))
print(json.dumps(result, indent=2))
