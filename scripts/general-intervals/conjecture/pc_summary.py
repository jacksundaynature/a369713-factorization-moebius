from sconj3 import POSTCHECK
def summary(tag):
    n=len(POSTCHECK); bad=[p for p in POSTCHECK if not all(p[5:9])]
    print(tag,"R2 rewrites checked",n,"post-condition violations",len(bad),
          "breakdown C1',C2',C3',SF fails:",[sum(1 for p in POSTCHECK if not p[i]) for i in range(5,9)],
          "non-iso among violations",sum(1 for p in bad if not p[9]),"non-iso total",sum(1 for p in POSTCHECK if not p[9]))
    for p in bad[:3]: print("  VIOL",p)
def summary2(tag):
    from sconj3 import CPRIME_FAIL
    print(tag, "R2 candidates rejected by (C'):", len(CPRIME_FAIL))
