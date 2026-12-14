"""Freeze complete column records from an interrupted run and print reproducible suffix jobs."""
import csv,json,pathlib,sys
source=pathlib.Path(sys.argv[1]);dest=pathlib.Path(sys.argv[2]);expected=int(sys.argv[3]);rows=[]
with source.open() as f:
    reader=csv.DictReader(f,delimiter='\t')
    for row in reader:
        try:r={k:int(row[k]) for k in ['id','orbit','ideal','bottom_mu','bad_A','zero_A']}
        except (TypeError,ValueError,KeyError):break
        if rows:assert r['id']>rows[-1]['id']
        rows.append(r)
        if len(sys.argv)>4 and len(rows)>=int(sys.argv[4]):break
with dest.open('w') as f:
    writer=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t');writer.writeheader();writer.writerows(rows)
plan=dict(prefix_columns=len(rows),expected_columns=expected,last_id=rows[-1]['id'],remaining_columns=expected-len(rows))
print(json.dumps(plan,indent=2));dest.with_suffix('.json').write_text(json.dumps(plan,indent=2))
