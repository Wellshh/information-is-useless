"""Run follow-up checks: raw coverage, multi-rate sweep, biased priors, and MBPP dedup."""
import csv
import json
import sys
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from decimal import Decimal as D
from collections import defaultdict,Counter
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'phase4'
sys.path.insert(0,str(BASE))
from stages import load,save,dump
from inputs import check
from crossings import analyze
from geometry import geometry,entropy,H,value,at
from bounds import I,h
from frontiers import Problem
from run import curve_rates
CASES=['mbpp_020','mbpp_026','mbpp_053']
RATES=[Q(1,10),Q(1,4),H,Q(3,4)]
def read(path):
    with path.open() as f:return list(csv.DictReader(f))
def index(rows):
    return {x['pair']:x for x in rows}
def rawdata(phase4):
    scores=defaultdict(list)
    top={}
    for r in read(phase4/'coverage.csv'):
        p=r['pair']
        n=int(r['n_per_state'])
        scores[p].append((Q(int(r['covered_A']),n),Q(int(r['covered_B']),n)))
        top[p]=(Q(int(r['opt_A']),n),Q(int(r['opt_B']),n))
    return scores,top

@lru_cache(None)
def flipbox(R):
    l,u=Q(0),H
    for _ in range(110):
        mid=(l+u)/2
        if (h(mid)-I(1-R)).sign()<0:l=mid
        else:u=mid
    return l,u
def bounds(sym,R):
    l,u=flipbox(R)
    return value(at(sym,u),u),value(at(sym,l),l)
def raw(out, phase4):
    data,top=rawdata(phase4)
    rel=index(read(phase4/'thresholds.csv'))
    rows=[];proofs=[]
    for p,v in data.items():
        x,y=top[p];O=(x+y)/2
        # A statewise additive constant translates all lines by the same
        # affine function. Subtract it when writing out the actual raw envelope.
        shifted=[(1+a-x,1+b-y) for a,b in v]
        r,d=analyze(p,shifted)
        check(r['unresolved']==0,p)
        f=Q(r['F0'])-1+O
        check(f==max(a+b for a,b in v)/2 and Q(r['C'])==O-f,p)
        _,sym,_,_,_=geometry(shifted)
        lo,hi=bounds(sym,H)
        be=f+(O-f)*H
        lo+=O-1;hi+=O-1
        check(hi<be or lo>be,p)
        for s in d['envelope']:
            s[2],s[3]=str(Q(s[2])+y-1),str(Q(s[3])+x-y)
        for s in d['sym']:s[2]=str(Q(s[2])+O-1)
        r.update(F0=str(f),oracle=str(O),BSC=float(lo),BEC=float(be),BEC_win=int(hi<be),
                 kink=int(r['L']==r['U']),relative_roots=rel[p]['roots'],opt_A=str(x),opt_B=str(y))
        rows.append(r);proofs.append(d)
    save(out,'raw.csv',rows);dump(out,'raw_roots.jsonl',proofs)
    print('Raw counts',Counter(r['roots'] for r in rows),flush=True)

def sweep(out, phase4):
    v=load(phase4)
    rows=[];proofs=[];curves=read(phase4/'curves.csv')
    half=index(read(phase4/'half_bit.csv'))
    for p,rewards in v.items():
        obj=Problem(rewards)
        for R in RATES:
            r,c=obj.solve(p,R)
            check(r['resolved'],p)
            if R==H:check(all(str(r[k])==half[p][k] for k in r),p+' frozen comparison')
            lo,hi=bounds(obj.sym,R)
            be=obj.f+obj.C*R
            check(hi<be or lo>be,p+' BSC/BEC')
            ml=Q(r['sym_lo'])-max(be,hi)
            mu=Q(r['sym_hi'])-max(be,lo)
            al=Q(r['opt_lo'])-Q(r['sym_hi'])
            au=Q(r['opt_hi'])-Q(r['sym_lo'])
            check(mu>=0 and au>=0,p+' order')
            mix_pos=max(0.,r['mix_pp'])
            asym_pos=max(0.,r['asym_pp'])
            r.update(BEC_win=int(hi<be),mix_positive=int(ml>0),asym_positive=int(al>0),
                     asym_larger=int(al>mu),mix_larger=int(ml>au),
                     mix_lo_pp=float(100*ml),mix_hi_pp=float(100*mu),
                     asym_lo_pp=float(100*al),asym_hi_pp=float(100*au),
                     recovery=(r['opt']-r['F0'])/float(obj.C),
                     share=asym_pos/(asym_pos+mix_pos) if al>0 else '')
            rows.append(r);proofs.append(c)
    p=CASES[-1];obj=Problem(v[p])
    for R in curve_rates(obj,p):
        r,c=obj.solve(p,R)
        check(r['resolved'],p)
        curves.append(r);proofs.append(c)
    save(out,'sweep.csv',rows);save(out,'curves.csv',curves)
    dump(out,'proofs.jsonl',proofs)
    print('Rates and curves',len(rows),len(curves),flush=True)
def biased(out, phase4):
    rows=[]
    pairs=load(phase4)
    for p in CASES:
        seg=geometry(pairs[p])[0]
        br={s[0] for s in seg[1:]}
        for pi in sorted({Q(i,1000) for i in range(0,1001)}|br):
            t=float(pi)
            if pi==0 or pi==1:
                cap=bs=0.;flip=Q(0)
            else:
                l,u=at(seg,pi)[:2]
                # Posterior odds move by a factor (1-p)/p or its inverse.
                a=l*(1-pi)/(pi*(1-l)+l*(1-pi))
                b=pi*(1-u)/(pi*(1-u)+u*(1-pi))
                flip=max(a,b)
                prior=entropy(pi)
                cap=prior-float((u-pi)/(u-l))*entropy(l)-float((pi-l)/(u-l))*entropy(u)
                bs=entropy(flip+pi*(1-2*flip))-entropy(flip)
                if pi in br:cap=bs=0.
            check(-1e-13<=bs<=cap+1e-13,p+' prior threshold')
            rows.append(dict(pair=p,prior=t,exact_pi=str(pi),kink=int(pi in br),I0=cap,I_BSC=bs,flip=float(flip)))
    save(out,'priors.csv',rows)
def dedup(out, phase4, root):
    m=json.loads((phase4/'manifest.json').read_text())
    def matrix(name):
        f=root/'data/matrices'/(name+'.csv')
        with f.open() as fp:return list(csv.reader(fp))
    a,b=matrix('mbpp'),matrix('unique')
    check(a[0]==b[0],'header')
    a,b=a[1:],b[1:]
    seen=set();deleted=set()
    for i,r in enumerate(a):
        label=r[0].split('/')[-1]
        if label in seen:deleted.add(i)
        seen.add(label)
    check([r for i,r in enumerate(a) if i not in deleted]==b and len(deleted)==4,'unique mapping')
    sat=defaultdict(set)
    rows=[]
    for rec in m['records']:
        name=rec['pair']
        if name.startswith('sat'):sat[name[-3:]].add(tuple(rec['cols']))
        if not name.startswith('mbpp'):continue
        path=root/rec['path']
        case=next(c for c in json.loads(path.read_bytes())['cases'] if c['d']==2)
        A,B=(sorted(set(case[k])&deleted) for k in ['left','right'])
        def effects(ids):
            return sorted(tuple(a[i][j+1] for j in rec['cols']) for i in ids)
        # Exact equality for first two moments after removing rows.
        def loss(ids):
            return [sum(int(a[i][j+1])*int(a[i][k+1]) for i in ids)
                    for j in rec['cols'] for k in rec['cols'] if j<=k]
        valid=len(A)==len(B) and loss(A)==loss(B)
        rows.append(dict(pair=name,left=str(A),right=str(B),n_removed=len(A)+len(B),
                         balanced=int(len(A)==len(B)),matched=int(valid),
                         identical_removed_patterns=int(effects(A)==effects(B))))
    check(len(sat)==100 and all(len(x)==1 for x in sat.values()),'SAT pools')
    save(out,'dedup.csv',rows)
    print('MBPP',sorted(deleted),Counter((x['n_removed'],x['matched']) for x in rows),flush=True)
def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('phase4', type=Path)
    parser.add_argument('--root', type=Path, required=True, help='root of the staged frozen inputs')
    args = parser.parse_args()
    args.output.mkdir()
    raw(args.output, args.phase4)
    sweep(args.output, args.phase4)
    biased(args.output, args.phase4)
    dedup(args.output, args.phase4, args.root)


if __name__ == '__main__':
    main()
