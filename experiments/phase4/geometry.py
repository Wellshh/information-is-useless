"""Exact rational envelope. Entries in a piece are left, right, intercept, slope."""
from fractions import Fraction as Q
from math import log, log1p
from inputs import check
H = Q(1,2)
def entropy(p):
    p = float(p)
    return 0. if p<=0 or p>=1 else (-p*log(p)-(1-p)*log1p(-p))/log(2)

def hull(rewards):
    best = {}
    for i,(a,b) in enumerate(rewards):
        m = a-b
        if m not in best or b>best[m][0]:
            best[m] = (b,i)
    lines = []
    for m,(b,i) in sorted(best.items()):
        while lines:
            l,c,d,_ = lines[-1]
            x = (c-b)/(m-d)
            if l is None or x>l:
                break
            lines.pop()
        lines.append((x if lines else None,b,m,i))
    seg = []
    for j,(l,b,m,i) in enumerate(lines):
        lo=max(Q(0),l or Q(0))
        hi=min(Q(1),lines[j+1][0]) if j+1<len(lines) else Q(1)
        if lo<hi:
            seg.append((lo,hi,b,m,i))
    return seg

def value(line,x):
    return line[2]+x*line[3]
def at(seg,x):
    return next(s for s in seg if s[0]<=x<=s[1])

def geometry(rewards):
    seg = hull(rewards)
    prior = at(seg,H)
    f0 = value(prior,H)
    L,U = prior[:2]
    if L==H or U==H:
        L=U=H
    pts=sorted({min(x,1-x) for s in seg for x in s[:2]}|{H})
    sym=[]
    for l,u in zip(pts,pts[1:]):
        x=(l+u)/2
        _,_,b,m,_=at(seg,x)
        _,_,c,d,_=at(seg,1-x)
        sym.append((l,u,(b+c+d)/2,(m-d)/2))
    check(value(sym[0],0)==1 and value(sym[-1],H)==f0<1,'endpoints')
    check(all(s[3]<=0 for s in sym),'nonmonotone')
    return seg,sym,f0,L,U
