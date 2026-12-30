"""Generate panel, half-bit, multi-budget summaries and LaTeX row files (v2.1)."""
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from statistics import median as med,quantiles
from e4 import RATES, check, index, read, save

def report(out, phase4, texdir):
    T=index(read(phase4/'thresholds.csv')); W=index(read(out/'raw.csv'))
    S=read(out/'sweep.csv'); B=index([r for r in S if r['R']=='0.5'])
    panels=dict(lcb='LCB',mbpp='MBPP',sat60='SAT 60 s',sat300='SAT 300 s',sat1200='SAT 1200 s',total='Pooled')
    def counts(t,keys,field):
        return sum(int(t[p][field]) for p in keys)
    def dist(t,keys):
        return '/'.join(str(sum(int(t[p]['roots'])==i for p in keys)) for i in range(4))
    def mid(t,keys,k):
        return med(float(t[p][k]) for p in keys)
    table=[];a=[];b=[]
    for tag,label in panels.items():
        keys=[p for p in T if p.startswith(tag+'_') or tag=='total']
        C=[100*float(Q(T[p]['C'])) for p in keys]
        l,m,u=quantiles(C,n=4,method='inclusive')
        r=dict(panel=tag,N=len(keys),C25=l,C50=m,C75=u,IB=mid(T,keys,'I_BSC'),
               I0=mid(T,keys,'I0'),delta=mid(T,keys,'delta_bits'),Z=counts(T,keys,'Z'),
               rawZ=counts(W,keys,'Z'),relative=dist(T,keys),raw=dist(W,keys),
               bec=counts(B,keys,'BEC_win'),rawbec=counts(W,keys,'BEC_win'),
               mix=counts(B,keys,'mix_positive'),asym=counts(B,keys,'asym_positive'),
               mix_pp=mid(B,keys,'mix_pp'),asym_pp=mid(B,keys,'asym_pp'),recovery=mid(B,keys,'recovery'))
        table.append(r)
        if tag=='total':a.append(r'\midrule');b.append(r'\midrule')
        a.append((label+' & {N} & {C50:.2f} [{C25:.2f}, {C75:.2f}] & {IB:.4f} & {I0:.4f} & {delta:.4f} & {Z} & {relative} & {raw}').format(**r)+r' \\')
        b.append((label+' & {N} & {bec} & {rawbec} & {mix} & {asym} & {asym_pp:.4f} & ').format(**r)+f"{100*r['recovery']:.1f}"+r' \\')
    save(out,'panels.csv',table)
    rates=[];d=[]
    for R in RATES:
        x=[r for r in S if float(r['R'])==float(R)]
        fields=['BEC_win','mix_positive','asym_positive','asym_larger','mix_larger']
        y={k:sum(int(r[k]) for r in x) for k in fields}
        shares=[float(r['share']) for r in x if r['share']]
        check(all(0.<=s<=1. for s in shares),'share range')
        y.update(bits=float(R),share=med(shares),share_min=min(shares),recovery=med(float(r['recovery']) for r in x),
                 mix_pp=med(float(r['mix_pp']) for r in x),asym_pp=med(float(r['asym_pp']) for r in x),
                 max_width=max(float(r['width']) for r in x))
        rates.append(y)
        d.append(('{bits:.2f} & {BEC_win} & {mix_positive} & {asym_larger} & {mix_pp:.5f} & {asym_pp:.5f} & ').format(**y)+f"{100*y['share']:.2f} & {100*y['recovery']:.1f}"+r' \\')
    save(out,'rates.csv',rates)
    texdir.mkdir(parents=True,exist_ok=True)
    for name,rows in [('panel',a),('half',b),('budget',d)]:
        (texdir/(name+'_rows.tex')).write_text('\n'.join(rows)+'\n')
    allrows=[]
    for p,t in T.items():
        u=W[p]
        allrows.append(dict(pair=p,relative_roots=t['roots'],raw_roots=u['roots'],relative_kink=int(t['L']==t['U']),
                            raw_kink=u['kink'],relative_Z=t['Z'],raw_Z=u['Z'],relative_BEC=B[p]['BEC_win'],raw_BEC=u['BEC_win']))
    save(out,'paired_changes.csv',allrows)
    print('BEC change',Counter((r['relative_BEC'],r['raw_BEC']) for r in allrows))
    print('kinks',Counter((r['relative_kink'],r['raw_kink']) for r in allrows))
    print('Z',Counter((r['relative_Z'],r['raw_Z']) for r in allrows))
    print('Half-bit share minimum',rates[2]['share_min'])

if __name__=='__main__':
    report(*map(Path, sys.argv[1:]))
