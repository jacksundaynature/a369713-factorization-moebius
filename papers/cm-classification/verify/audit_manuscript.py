"""Check manuscript arithmetic, artifact coverage, and formatting invariants.

This is an editorial audit, not a checker of the mathematical proofs.
Run after all mathematical verification commands have succeeded.
"""
import hashlib
import gzip
import getpass
import json
import re
from pathlib import Path

if not __debug__:
    raise SystemExit('Assertions must be enabled')
ROOT = Path(__file__).resolve().parents[1]
paper = (ROOT / 'paper.md').read_text()
assert paper.startswith('Rendering note: this file uses GitHub-flavoured Markdown with MathJax.\n')
assert "Produced by AI systems (OpenAI Codex as author and referee, Anthropic Claude as coordinator); see Section 'Provenance and reliability'" in paper  # author line restored by the coordinator on 2026-12-14
assert len(re.findall(r'^> (?:Claim|Evidence|Status):',paper,re.M))==3
assert '\n2026-12-14\n' in paper
abstract = paper.split('## Abstract\n\n')[1].split('\n\n## 1.')[0]
assert len(abstract.split()) <= 200
assert re.findall(r'^## (\d+)\.', paper, re.M) == list(map(str, range(1, 13)))
assert list(map(int, re.findall(r'\\tag\{(\d+)\}', paper))) == list(range(1, 41))
assert '\\begin{aligned}' not in paper and '\\newcommand' not in paper
assert '$$' not in paper
assert not re.search(r'[\w.+-]+@[\w.-]+\.[a-zA-Z]{2,}', paper)
assert all(f'**Theorem {letter} (computer-assisted classification).' in paper for letter in 'ABC')

generated = (ROOT / 'shape_table.md').read_text().strip()
assert '[shape_table.md](shape_table.md)' in paper
assert len(generated.splitlines()) == 140
data = json.loads((ROOT / 'definition_checks.json').read_text())
assert [sum(r[i] for r in data['counts']) for i in range(1, 6)] == [138,111,122,111,109]
assert len(data['hook_4_1'])==12 and data['hook_4_1'][-1]['mu']==1

# Check every math span and table; these are source checks, not a visual preview.
fence=None; math_blocks=[]; inline_math=[]; block=[]; columns=None
for lineno,line in enumerate(paper.splitlines(),1):
    stripped=line.strip()
    if stripped.startswith('```'):
        if fence is None:
            fence=stripped[3:];block=[]
        else:
            assert stripped=='```',lineno
            if fence=='math':math_blocks.append('\n'.join(block))
            fence=None
        continue
    if fence is not None:
        block.append(stripped)
        continue
    spans=re.findall(r'\$([^$\n]+)\$',line)
    inline_math.extend(spans)
    assert '$' not in re.sub(r'\$[^$\n]+\$','',line),lineno
    assert all('*' not in math and '\\tag' not in math for math in spans),lineno
    if stripped.startswith('|'):
        assert all('|' not in math for math in spans),lineno
        count=stripped.count('|')
        if columns is None:columns=count
        assert count==columns,(lineno,count,columns)
    else:columns=None
assert fence is None
assert len(re.findall(r'\\tag\{\d+\}', '\n'.join(math_blocks)))==40
assert re.search(r'5\. .*?\n\n   ```math\n   .*?\\tag\{1\}\n   ```',paper)
assert all('*' not in math for math in math_blocks)
rendering={
    'source_checks':'PASS', 'display_blocks':len(math_blocks),
    'inline_math_spans':len(inline_math),
    'inline_spans_with_underscores':sum('_' in math for math in inline_math),
    'numbered_displays':40, 'raw_table_math_bars':0, 'literal_math_stars':0,
    'visual_preview':'BLOCKED',
    'reason':'The local rendering-tool invocation required approval, but the approval policy is never. That line was stopped; no visual MathJax or hosted GitHub preview is claimed.',
}
(ROOT/'rendering_check.json').write_text(json.dumps(rendering,indent=2)+'\n')

# Scan compressed certificates as well as text; no personal local paths are
# included in this checker's own patterns or output.
roots=('Users','home','private','usr','opt','tmp','var','Applications','Library')
slash=chr(47)
local_paths=re.compile('|'.join(re.escape(slash+x+slash) for x in roots))
email=re.compile(r'[\w.+-]+@[\w.-]+\.[a-zA-Z]{2,}')
account=re.compile(r'(?<![\w])'+re.escape(getpass.getuser())+r'(?![\w])')
privacy_hits=[];scanned=0
for path in ROOT.rglob('*'):
    if not path.is_file():continue
    raw=gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes()
    content=raw.decode('utf-8',errors='replace');scanned+=1
    if local_paths.search(content) or email.search(content) or account.search(content):
        privacy_hits.append(str(path.relative_to(ROOT)))
assert not privacy_hits,privacy_hits

# The raw obstruction boundary ranks and all nonzero Betti numbers.
ranks = {
    '4_4': [1,40,267,574,379],
    '4_2_2': [1,61,517,1310,991],
    '2_2_2_2': [1,114,1211,3471,2841],
    '8_2': [1,54,459,1186,926],
    '15': [1,74,850,2672,2383],
}
expected = {'4_4':[0,0,0,0,0], '4_2_2':[0,0,0,0,4],
            '2_2_2_2':[0,0,0,0,15], '8_2':[0,0,0,0,6],
            '15':[0,0,0,1,23]}
for key, r in ranks.items():
    f = data[key]['f']
    assert [f[i]-r[i]-(r[i+1] if i+1<len(r) else 0) for i in range(len(f))] == expected[key]
    assert '('+','.join(map(str,f))+')' in paper
    assert '('+','.join(map(str,r))+')' in paper

integral = json.loads((ROOT / 'integral_maxima_replay.json').read_text())
assert sum(r['intervals'] for r in integral) == 27131
assert all(r['torsion_intervals']==2 for r in integral)
for p in (ROOT / 'certificates').glob('integral_*.jsonl'):
    for line in p.read_text().splitlines():
        r=json.loads(line)
        for degree, g in r['homology'].items():
            if int(degree) < r['dimension']:
                assert not g['free'] and all(t==2 for t in g['torsion'])
recursive = json.loads((ROOT / 'recursive_replay.json').read_text())
assert len(recursive)==14
assert len(re.findall(r'^PASS ',(ROOT/'recursive_replay.log').read_text(),re.M))==14
assert 'PASS global (8,2): integral top rank 9 and simply connected' in (ROOT/'global_8_2.log').read_text()
assert re.findall(r'^PASS (P[1-5]) ',(ROOT/'core_direct_replay.log').read_text(),re.M)==['P1','P2','P3','P4','P5']

references=set(re.findall(r'`((?:certificates|verify)/[^`]+)`',paper))
missing=sorted(p for p in references if not (ROOT/p).exists())
assert not missing, missing
files=sorted([p for d in ('certificates','verify') for p in (ROOT/d).iterdir() if p.is_file()])
manifest=[{'path':str(p.relative_to(ROOT)), 'bytes':p.stat().st_size,
           'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]
(ROOT/'certificate_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
result={'abstract_words':len(abstract.split()),'manuscript_words':len(paper.split()),
        'sections':12,'numbered_equations':40,'shape_rows':138,
        'certificate_files':len(list((ROOT/'certificates').iterdir())),
        'manifest_entries':len(manifest), 'missing_required_files':missing,
        'rendering_source_checks':rendering,
        'privacy_files_scanned':scanned, 'privacy_hits':privacy_hits,
        'scope':'Editorial consistency and artifact audit; not a proof check'}
(ROOT/'manuscript_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS manuscript audit',json.dumps(result))
