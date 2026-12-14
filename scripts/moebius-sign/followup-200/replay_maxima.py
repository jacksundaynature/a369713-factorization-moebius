import json,pathlib,subprocess
root=pathlib.Path(__file__).resolve().parent
rows=[]
for sh in [(19,),(11,4),(5,4,4),(12,4),(7,2,2,2,2)]:
 key='_'.join(map(str,sh));out=root/('replay_'+key+'.json')
 subprocess.run([str(root/'orbit_stabilizer'),str(out),'all',*map(str,sh)],check=True,timeout=1100)
 a=json.loads(out.read_text());b=json.loads((root.parent/'REQ-197'/('audit_'+key+'.json')).read_text())
 assert a['N']==b['N'] and a['pairs']==b['intervals']
 for k in 'AB':
  assert a['bad'+k]==b[k]['bad'] and a['zero'+k]==b[k]['zero']
 rows.append(a);print('PASS',sh,flush=True)
(root/'inherited_replay.json').write_text(json.dumps(rows,indent=2))
