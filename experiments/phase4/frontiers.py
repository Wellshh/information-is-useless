"""Compute symmetric and unrestricted rate-distortion frontiers with dual bounds.
Uses dimensionless b=beta*C (information in bits, BA objective in nats).
The floating search only proposes supports and prices; bounds come from bounds.I.
"""
from math import exp, log, log1p, fsum
from itertools import combinations
from functools import lru_cache
from geometry import Q,H,entropy,geometry
from bounds import D,I,LN,h,dec
from inputs import check
from controls import increasing_root
LOG2=log(2.)
ZERO=D(0)
ONE=D(1)
TOL=D('1e-10')

def logsum(xs):
    m=max(xs)
    return m+log(fsum(exp(x-m) for x in xs))

def ba(cost,b,support):
    # One exact support optimization accelerates the fixed-point iteration.
    # Put a small positive mass on every label, then carry out full BA updates.
    n=len(cost)
    initial=dict(support)
    logs=[log((1-1e-13)*initial.get(i,0.)+1e-13/n) for i in range(n)]
    a=[-b*x for x,y in cost]
    c=[-b*y for x,y in cost]
    for iteration in range(1,161):
        z=logsum([x+y for x,y in zip(logs,a)])
        t=logsum([x+y for x,y in zip(logs,c)])
        gain=[logsum((x-z,y-t))-LOG2 for x,y in zip(a,c)]
        logs=[x+y for x,y in zip(logs,gain)]
        scale=logsum(logs)
        logs=[x-scale for x in logs]
        if iteration>=3 and max(gain)<2e-13:
            break
    return [(i,exp(x)) for i,x in enumerate(logs) if exp(x)>0],iteration,max(gain)

def support_point(cost,b):
    # Maximize z_A*z_B on a planar convex hull. A boundary point uses at most
    # two actions. A pair need only be tested when the coordinates trade off.
    x=[exp(-b*a) for a,c in cost]
    y=[exp(-b*c) for a,c in cost]
    i=max(range(len(x)),key=lambda k:x[k]*y[k])
    best=x[i]*y[i]
    support=[(i,1.)]
    for i,j in combinations(range(len(x)),2):
        dx=x[i]-x[j]
        dy=y[i]-y[j]
        if dx*dy>=0:continue
        numer=dx*y[j]+dy*x[j]
        denom=-2*dx*dy
        if not 0<numer<denom:continue
        v=numer/denom
        obj=(x[j]+v*dx)*(y[j]+v*dy)
        if obj>best:
            best=obj
            support=[(i,v),(j,1-v)]
    if len(support)==1:return 0.,support
    (i,v),(j,w)=support
    u=v*x[i]/(v*x[i]+w*x[j])
    t=v*y[i]/(v*y[i]+w*y[j])
    return entropy((u+t)/2)-(entropy(u)+entropy(t))/2,support

def sym_point(pieces,b):
    best=-float('inf')
    for l,u,a,m in pieces:
        e=exp(-m*b)
        p=min(u,max(l,e/(1+e)))
        r=1-entropy(p)
        score=-b*(a+m*p)-LOG2*r
        if score>best:
            best=score
            opt=(r,p)
    return opt

def prices(fun,R):
    lo,hi=0.,1.
    left=(0.,None)
    right=fun(hi)
    while right[0]<R and hi<128:
        lo,left=hi,right
        hi*=2
        right=fun(hi)
    check(right[0]>=R,'unbracketed price')
    for _ in range(51):
        b=(lo+hi)/2
        if b==lo or b==hi:break
        cur=fun(b)
        if cur[0]<R:lo,left=b,cur
        else:hi,right=b,cur
    check(lo>0,'price near zero')
    return [(lo,left),(hi,right)]

def sharing(points,F,R):
    # Outer rounding: each rate is an upper bound, each reward a lower bound.
    points=[(ZERO,I(F).l),(ONE,ONE)]+points
    lower=I(F).l
    for a,x in points:
        if a>R:continue
        lower=max(lower,x)
        for b,y in points:
            if b>R and y>x:
                w=(I(R)-a)/(I(b)-a)
                lower=max(lower,(I(x)+w*(I(y)-x)).l)
    return lower

def str_support(s):
    return [[i,str(v)] for i,v in s]

def gibbs_bounds(cost,C,R,b,support):
    # The supplied positive weights define an exact probability after normalization.
    # exp is only applied to nonpositive arguments. Reference divergence upper
    # bounds actual information. Every retained action is included in M.
    beta=I(b)/C
    x=[(-beta*a).exp() if a else I(1) for a,c in cost]
    y=[(-beta*c).exp() if c else I(1) for a,c in cost]
    norm=sum(I(w) for i,w in support)
    v=[(i,I(w)/norm) for i,w in support]
    z=sum(w*x[i] for i,w in v)
    t=sum(w*y[i] for i,w in v)
    B=-(z.ln()+t.ln())/2
    dist=sum(w*(x[i]*cost[i][0]/z+y[i]*cost[i][1]/t) for i,w in v)/2
    rate=(B-beta*dist)/LN
    M=max(((u/z+v0/t)/2).u for u,v0 in zip(x,y))
    ub=1-(B-I(M).ln()-LN*R)/beta
    return (max(ZERO,rate.u),(1-dist).l),min(ONE,ub.u)

def unrestricted(v,C,R):
    costs=[(1-x,1-y) for x,y in v]
    cost=[(float(a/C),float(c/C)) for a,c in costs]
    search=prices(lambda b:support_point(cost,b),float(R))
    points=[]
    upper=ONE
    proof=[]
    for b,(r,support) in search:
        # The support optimizer can jump across a linear face at a price tie.
        weights,steps,resid=ba(cost,b,support)
        weights=[(i,D(str(w))) for i,w in weights]
        point,u=gibbs_bounds(costs,C,R,D(str(b)),weights)
        upper=min(upper,u)
        points.append(point)
        proof.append(dict(b=str(b),weights=str_support(weights),updates=steps,logM=resid))
    lower=sharing(points,1-C,R)
    return lower,upper,proof

def sym_bounds(sym,C,R,b,p):
    # Evaluate a supporting tangent on each closed affine piece. Any interior
    # tangent point yields an upper bound, even with a rounded stationary point.
    rho=LN*C/b
    vals=[]
    for l,u,a,m in sym:
        if m==0:
            vals.append((I(a)-rho*(1-h(u))).u)
            continue
        z=(I(m)*b/C).exp()
        t=min(u,max(l,Q((z/(1+z)).u)))
        if not 0<t<1:raise ArithmeticError('tangent at zero')
        deriv=I(m)+rho*I((1-t)/t).ln()/LN
        score=I(a+m*t)-rho*(1-h(t))
        vals.extend((score+deriv*(q-t)).u for q in (l,u))
    S=next(a+m*p for l,u,a,m in sym if l<=p<=u)
    return ((1-h(p)).u,I(S).l),min(ONE,(rho*R+max(vals)).u)

def symmetric(sym,C,R):
    pieces=[(float(l),float(u),float((1-a)/C),float(-m/C)) for l,u,a,m in sym]
    search=prices(lambda b:sym_point(pieces,b),float(R))
    points=[]
    upper=ONE
    proof=[]
    for b,(r,p) in search:
        x,u=sym_bounds(sym,C,R,D(str(b)),Q(str(p)))
        points.append(x)
        upper=min(upper,u)
        proof.append(dict(b=str(b),p=str(p)))
    return sharing(points,1-C,R),upper,proof

@lru_cache(None)
def flip(R):
    if R==0:return .5
    if R==1:return 0.
    return increasing_root(lambda t:entropy(t)-(1-float(R)))

class Problem:
    def __init__(self,v):
        self.all=v
        seg,self.sym,self.f,L,U=geometry(v)
        self.C=1-self.f
        self.indices=[s[-1] for s in seg]
        self.v=[v[i] for i in self.indices]
        self.random=sum(x+y for x,y in v)/(2*len(v))

    def solve(self,name,R,full=False):
        C=self.C
        p=Q(str(flip(R)))
        bsc=next(a+m*p for l,u,a,m in self.sym if l<=p<=u)
        bec=self.f+C*R
        if R in (0,1):
            al,au=I(bec).l,I(bec).u
            sl,su=al,au
            a=s=[]
        else:
            al,au,a=unrestricted(self.all if full else self.v,C,R)
            sl,su,s=symmetric(self.sym,C,R)
        check(au>=al and su>=sl and au>=sl,'inconsistent bounds '+name)
        scope=max(au-al,su-sl)
        ok=scope<=TOL
        bs=float(bsc)
        be=float(bec)
        vs=float((sl+su)/2)
        va=float((al+au)/2)
        check(vs+1.1e-10>=max(bs,be) and va+1.1e-10>=vs,'ordering '+name)
        row=dict(pair=name,R=float(R),p=float(p),F0=float(self.f),random=float(self.random),
                 oracle=1,BSC=bs,BEC=be,sym=vs,opt=va,
                 sym_lo=str(sl),sym_hi=str(su),opt_lo=str(al),opt_hi=str(au),
                 width=float(scope),resolved=int(ok),
                 mix_pp=100*(vs-max(bs,be)),asym_pp=100*(va-vs))
        for label in ('BSC','BEC','sym','opt','random','F0','oracle'):
            row[label+'_gain_pp']=100*(row[label]-float(self.f))
            if label!='oracle':row[label+'_gap_pp']=100*(va-row[label])
        cert=dict(pair=name,R=str(R),actions=list(range(len(self.all))) if full else self.indices,
                  BA=a,sym=s)
        return row,cert
