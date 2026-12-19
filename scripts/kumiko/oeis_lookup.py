"""OEIS の JSON 検索(読むだけ)。使い方: python3 -I oeis_lookup.py 1,3,6,15"""
import json, sys, urllib.request, urllib.parse
q = sys.argv[1]
url = "https://oeis.org/search?fmt=json&q=" + urllib.parse.quote(q)
req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
d = json.load(urllib.request.urlopen(req, timeout=60))
res = d if isinstance(d, list) else (d.get("results") or [])
if not res:
    print("no match:", q)
for r in res[:8]:
    print("A%06d" % r["number"], r["name"][:160])
