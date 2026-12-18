import json,verify
D=json.load(open('smaller.json'))
verify.W=tuple(D['w']);verify.y=tuple(D['y'])
verify.main("smaller_verified.json")
