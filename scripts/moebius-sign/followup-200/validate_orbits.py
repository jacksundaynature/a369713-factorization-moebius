"""Reproduce known full audits using the compressed symmetry implementation."""
import json,subprocess,pathlib
ROOT=pathlib.Path(__file__).resolve().parent
OLD=ROOT.parent/'REQ-197'
rows=[]
for sh in [(5,5),(12,2),(8,2,2),(5,4,4,2),(7,2,2,2),(6,4,2,2),(5,4,3,2),(4,4,4,2)]:
    key='_'.join(map(str,sh)); out=ROOT/('test_'+key+'.json')
    subprocess.run([str(ROOT/'orbit_audit'),str(out),'all',*map(str,sh)],check=True,timeout=1100)
    a=json.loads(out.read_text());b=json.loads((OLD/('audit_'+key+'.json')).read_text())
    assert a['N']==b['N'] and a['pairs']==b['intervals']
    assert a['evaluated']==b['computed_pairs'] and a['orbits']==b['upper_orbits']
    for prop in 'AB':
        assert a['bad'+prop]==b[prop]['bad']
        assert a['zero'+prop]==b[prop]['zero']
    rows.append(dict(shape=sh,N=a['N'],pairs=a['pairs'],status='PASS'))
    print(rows[-1],flush=True)
(ROOT/'orbit_validation.json').write_text(json.dumps(rows,indent=2))
