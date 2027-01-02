"""Run the main empirical experiments and write outputs to a new directory."""
import argparse
from pathlib import Path
from fractions import Fraction as Q
from inputs import check,cases
from stages import e1,e2,load,save,dump,PILOT
from controls import analytic
from frontiers import Problem,H
from geometry import entropy

def curve_rates(obj,name):
    from crossings import analyze
    row,det=analyze(name,obj.all)
    anchors=[row['I0'],row['I_BSC']]+[t['rate'] for t in det['roots']]
    anchors.extend(1-entropy(s[0]) for s in obj.sym if s[0]>0)
    rates={Q(i,100) for i in range(101)}
    rates.update(Q(i,10**d) for i in range(1,10) for d in range(3,8))
    for r in anchors:
        for k in (.99,.999,1.,1.001,1.01):
            if 0<k*r<1:rates.add(Q(str(k*r)))
    return sorted(rates)

def e3(out,pairs,controls):
    rows=[]
    proofs=[]
    errors=[]
    for g,v in controls.items():
        obj=Problem(v)
        for i in range(21):
            R=Q(i,20)
            row,c=obj.solve('s='+str(1-g),R)
            b,e,a,contact=analytic(g,R)
            err=max(abs(b-row['BSC']),abs(e-row['BEC']),abs(a-row['opt']),abs(a-row['sym']))
            check(err<1e-10 and row['resolved'],'parity frontier at '+str((g,R,err)))
            errors.append(err)
            row.update(analytic_opt=a,analytic_BSC=b,analytic_BEC=e,contact=contact,error=err)
            rows.append(row)
            proofs.append(c)
    save(out,'parity_frontier.csv',rows)
    dump(out,'parity_proofs.jsonl',proofs)
    print('Control rates:',len(rows),'max error',max(errors),flush=True)
    half=[]
    checks=[]
    curves=[]
    proofs=[]
    for p in dict.fromkeys([*PILOT,*pairs]):
        obj=Problem(pairs[p])
        row,c=obj.solve(p,H)
        full,w=obj.solve(p,H,full=True)
        check(max(full['opt'],row['opt'])-min(full['opt'],row['opt'])<=1e-10,p+' reduction')
        from decimal import Decimal as D
        check(max(D(full['opt_lo']),D(row['opt_lo']))<=min(D(full['opt_hi']),D(row['opt_hi'])),p+' disjoint certificates')
        half.append(row)
        checks.append(dict(pair=p,all70=full['opt'],all70_lo=full['opt_lo'],all70_hi=full['opt_hi'],
                           retained=len(obj.v),difference=abs(full['opt']-row['opt']),resolved=full['resolved']))
        proofs.extend([c,w])
        if p in PILOT:
            for R in curve_rates(obj,p):
                if R==H:
                    curves.append(row)
                    continue
                r,t=obj.solve(p,R)
                curves.append(r)
                proofs.append(t)
    save(out,'half_bit.csv',half)
    save(out,'reduction.csv',checks)
    save(out,'curves.csv',curves)
    dump(out,'proofs.jsonl',proofs)
    print('Frontiers:',len(half),'half-bit pairs,',len(curves),'case points, max width',
          max(x['width'] for x in half+curves),'unresolved',
          sum(1-x['resolved'] for x in half+curves+checks),flush=True)
    check(all(x['resolved'] for x in half+curves+checks),'check unresolved frontier records')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path,help='new directory, must not already exist')
    ap.add_argument('--root', type=Path, required=True, help='root of the staged frozen inputs')
    args=ap.parse_args()
    out=args.output
    out.mkdir(parents=True,exist_ok=False)
    pairs=cases(args.root,out)
    check(pairs==load(out),'coverage round trip')
    print('Inputs: 388 pairs, 27160 actions, 54320 state counts',flush=True)
    controls=e1(out)
    d=e2(out,pairs)
    check(not any(x['unresolved'] for x in d),'check unresolved roots')
    e3(out,pairs,controls)
if __name__=='__main__':
    main()
