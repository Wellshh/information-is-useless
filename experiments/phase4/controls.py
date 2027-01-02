"""Analytic checks for the parity family and the three-reversal example."""
from inputs import ACT,LOW,check
from geometry import Q,H,entropy,geometry,at,value
from crossings import analyze
from math import log
from itertools import product

def parity(g):
    worlds=[{},{}]
    for x,y,a,b in product(range(8),range(8),range(2),range(2)):
        mask=x+8*y+64*a+128*b
        p=g**(2-a-b)*(1-g)**(a+b)/16
        for i,w in enumerate(worlds):
            w[mask]=p if x.bit_count()%2==1-i and y.bit_count()%2==i else Q(0)
    for w in worlds:
        check(len(w)==256 and sum(w.values())==1,'parity mass')
    def counts(s):
        return tuple(sum(v for m,v in w.items() if m&s) for w in worlds)
    check(all(len(set(counts(s)))==1 for s in LOW),'parity report')
    return [counts(s) for s in ACT]

def increasing_root(f,l=0.,u=.5):
    for _ in range(80):
        x=(l+u)/2
        if f(x)<0:l=x
        else:u=x
    return (l+u)/2

def analytic(g,R):
    g=float(g)
    delta=g/4
    f=1-g*delta
    p=.5 if R==0 else 0. if R==1 else increasing_root(lambda t:entropy(t)-(1-R))
    bsc=1-delta*min(g,p)
    bec=f+(1-f)*R
    pt=increasing_root(lambda t:g*log(t)+(1-g)*log(1-t)+log(2),u=g) if g<.5 else .5
    rt=1-entropy(pt)
    best=f+R/rt*delta*(g-pt) if R<rt else bsc
    return bsc,bec,best,rt

def control(g):
    v=parity(g)
    row,det=analyze('s='+str(1-g),v)
    seg,sym,f0,L,U=geometry(v)
    check(L==g and U==1-g and f0==1-g*g/4,'parity plateau')
    check(row['roots']==int(g<H),'parity crossings')
    check(abs(row['I0']-(1-entropy(g)))<1e-14 and row['delta_bits']==0,'capacity')
    for s in seg:
        for q in s[:2]:
            check(value(s,q)==1-g*min(q,1-q,g)/4,'analytic envelope')
    if g<H:
        x=increasing_root(lambda t:1/float(g)-entropy(t)/t,u=float(g))
        check(abs(x-det['roots'][0]['p'])<1e-14,'analytic crossing')
    return v,row,det

def three_check():
    labs=[(50,0),(0,50),(9,2),(2,9)]+[(5,5)]*66
    v=[(1-Q(a,28000),1-Q(b,28000)) for a,b in labs]
    row,d=analyze('three',v)
    check(row['roots']==3,'three reversals')
    for r,(a,b) in zip(d['roots'],[(Q(4,1509),Q(5,1886)),(Q(259,1725),Q(362,2411)),(Q(843,2042),Q(1139,2759))]):
        check(a<Q(r['lo'])<Q(r['hi'])<b,'Lean brackets')
    return d
