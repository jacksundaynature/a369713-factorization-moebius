import sys; sys.path.insert(0,'.')
from lifts import *
C2=Pair([1,2,5,5,5,8,12],[10,13,15]).build(); X=Pair([1,2,3,4,4,4,7],[5,8,12]).build()
print('C2 ~ (1,2,3,4^3,7;5,8,12): interval', iso(C2.interval_graph(),X.interval_graph()) is not None, 'diagram', iso(C2.diagram_graph(),X.diagram_graph()) is not None)
C1=Pair([1,1,1,3,3,3,5],[2,6,9]).build(); PD=Pair([1,3,3,3,5,20,20],[6,9,40]).build()
print('C1 ~ Delta x B1 presentation: interval', iso(C1.interval_graph(),PD.interval_graph()) is not None, 'diagram', iso(C1.diagram_graph(),PD.diagram_graph()) is not None)
