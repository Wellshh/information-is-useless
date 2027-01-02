"""Isolate all interior BSC/BEC crossings using interval arithmetic and tangent checks."""
from geometry import Q,H,value,geometry,entropy
from inputs import check, ACT
from bounds import I,dec,h,LN,D
from functools import lru_cache

eh = lru_cache(maxsize=1024)(h)
def scan(sym,C):
    brackets=[]
    unresolved=[]
    for s in sym:
        l,u,b,m=s
        def sign(x):
            if x==0 or x==H:return 0
            return (I(value(s,x)-1)+eh(x)*C).sign()
        def bracket(a,z,sa,sz):
            if sa*sz>=0:return
            while z-a>Q(1,10**16):
                t=(a+z)/2
                if sign(t)==sa:a=t
                else:z=t
            brackets.append(dict(lo=str(a),hi=str(z),p=float((a+z)/2),
                                 left=sa,right=sz,rate=1-entropy((a+z)/2)))
        try:
            sl,su=sign(l),sign(u)
            if sl*su<0:
                bracket(l,u,sl,su)
                continue
            # A strict positive value splits the segment. Otherwise certify
            # negativity on its entirety by an upper supporting tangent.
            p=Q(1/(1+(-dec(m/C)*D(2).ln()).exp()))
            t=min(u,max(l,p))
            if t==H and m==0:
                check(su==0 and sl<=0,'flat last branch')
                continue
            if t==0 or t==H:
                raise ArithmeticError('peak rounded to endpoint')
            ft=I(value(s,t)-1)+eh(t)*C
            if ft.l>0:
                bracket(l,t,sl,1)
                bracket(t,u,1,su)
            else:
                slope=I(m)+I(C)*(I((1-t)/t).ln()/LN)
                if max((ft+slope*(x-t)).u for x in (l,u))>=0:
                    raise ArithmeticError('peak could not be separated')
        except ArithmeticError as e:
            unresolved.append([str(l),str(u),str(e)])
    return brackets,unresolved

def analyze(name,rewards):
    seg,sym,f,L,U=geometry(rewards)
    C=1-f
    r,fail=scan(sym,C)
    if not fail:
        check(len(r)%2==int(L<U),name+' parity')
        check(all(t['left']==(-1)**i and t['right']==-t['left'] for i,t in enumerate(r)),name+' orientation')
        check(all(Q(a['hi'])<Q(b['lo']) for a,b in zip(r,r[1:])),name+' overlapping roots')
    w=(U-H)/(U-L) if L<U else Q(1)
    cap=1-dec(w)*eh(L).l-dec(1-w)*eh(U).l
    bsc=1-eh(max(L,1-U)).l
    if L==U:cap=bsc=D(0)
    if L+U==1:cap=bsc
    check((cap>bsc)==(L<H<U and L+U!=1),'asymmetry')
    entry=dict(pair=name,F0=str(f),C=str(C),L=str(L),U=str(U),I0=float(cap),I_BSC=float(bsc),
               delta_bits=float(cap-bsc),Z=int(L<H<U and (L==0 or U==1)),
               retained=len(seg),roots=len(r) if not fail else '',unresolved=len(fail))
    detail=dict(pair=name,envelope=[[str(l),str(u),str(b),str(m),ACT[i]] for l,u,b,m,i in seg],
                sym=[list(map(str,s)) for s in sym],roots=r,unresolved=fail)
    return entry,detail
