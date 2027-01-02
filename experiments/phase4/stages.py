"""Helpers for saving outputs and running the main threshold/crossing pipeline."""
from inputs import csv,json,check,cases,Q,ACT
from controls import three_check,control
from crossings import analyze
PILOT=('mbpp_020','mbpp_026')
def save(out,name,rows):
    with (out/name).open('w',newline='') as f:
        writer=csv.DictWriter(f,list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
def dump(out,name,rows):
    (out/name).write_text(''.join(json.dumps(x,allow_nan=False)+'\n' for x in rows))
def load(out):
    pairs={}
    with (out/'coverage.csv').open() as f:
        for p,m,a,b,n,x,y in list(csv.reader(f))[1:]:
            v=pairs.setdefault(p,[])
            check(int(m)==ACT[len(v)],'mask order')
            v.append((Q(int(a),int(x)),Q(int(b),int(y))))
    check(len(pairs)==388 and all(len(v)==70 for v in pairs.values()),'coverage dimensions')
    return pairs

def e1(out):
    rows=[]
    details=[three_check()]
    controls={}
    for s in range(50,91):
        g=Q(100-s,100)
        v,r,d=control(g)
        rows.append(r)
        details.append(d)
        controls[g]=v
    save(out,'parity.csv',rows)
    dump(out,'control_roots.jsonl',details)
    print('Parity controls (41) and three-reversal check passed',flush=True)
    return controls

def e2(out,pairs):
    rows,details=[],[]
    for p in dict.fromkeys([*PILOT,*pairs]):
        r,d=analyze(p,pairs[p])
        rows.append(r)
        details.append(d)
    save(out,'thresholds.csv',rows)
    dump(out,'roots.jsonl',details)
    print('Crossings:',len(rows),'pairs, unresolved segments:',sum(r['unresolved'] for r in rows),flush=True)
    return details
