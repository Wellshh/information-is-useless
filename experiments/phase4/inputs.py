"""Load task matrices and rebuild exact coverage counts for each matched batch pair."""
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

PANELS = dict(lcb=(1055,20,35), mbpp=(973,20,100), sat60=(1614,31,89),
              sat300=(1614,31,83), sat1200=(1614,31,81))
def masks(d):
    return tuple(sum(1 << j for j in t) for t in combinations(range(8), d))
ACT = masks(4)
LOW = masks(1) + masks(2)

def check(ok, what):
    if not ok:
        raise ValueError(what)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def table(file, rows, cols):
    with file.open(encoding='utf-8-sig', newline='') as f:
        it = csv.reader(f)
        headers = next(it)[1:]
        raw = list(it)
    check(len(raw)==rows and len(headers)==len(set(headers))==cols, str(file))
    check(len({r[0] for r in raw})==rows, 'duplicate task IDs')
    check(all(len(r)==cols+1 and set(r[1:]) <= {'0','1'} for r in raw), 'nonbinary input')
    return headers, [list(map(int,r[1:])) for r in raw]

def projected(rows, cols, indices):
    return Counter(sum(rows[i][c]<<k for k,c in enumerate(cols)) for i in indices)

def verify_pair(rows, cols, t):
    a,b = t['left'],t['right']
    check(len(cols)==len(set(cols))==8 and all(type(c)==int and 0<=c<len(rows[0]) for c in cols),'columns')
    check(len(a)==len(b)>0 and len(set(a+b))==len(a+b)==t['retained']
          and all(type(i)==int and 0<=i<len(rows) for i in a+b) and t['m']==len(rows),'rows')
    worlds = [projected(rows,cols,w) for w in (a,b)]
    low = [[sum(n for x,n in w.items() if x&s==s) for s in LOW] for w in worlds]
    check(low[0]==low[1], 'joint success mismatch')
    counts = [[sum(n for x,n in w.items() if x&s) for s in ACT] for w in worlds]
    opt = list(map(max,counts))
    ms = max(map(sum,zip(*counts)))
    check(min(opt)>0 and sum(opt)>ms, 'common optimum or empty state')
    check(opt==[t['opt1'],t['opt2']] and ms==t['maxsum']
          and sum(opt)-ms==t['count_gap'],'archived counts')
    for i in (0,1):
        best = {s for s,k in zip(ACT,counts[i]) if k==opt[i]}
        check(best==set(t[f'opt{i+1}_masks']), 'archived optima')
    rewards = [(Q(x,opt[0]),Q(y,opt[1])) for x,y in zip(*counts)]
    return counts, low[0], rewards

def cases(root, out):
    base = root/'experiments/releases/v3/v2/base/empirical/stress'
    manifest = {'schema':1,'index_base':0,'mask_bit_j':'local column j','low_masks':LOW,
                'action_masks':ACT,'matrices':{},'records':[]}
    pairs = {}
    with (out/'coverage.csv').open('w',newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['pair','mask','covered_A','covered_B','n_per_state','opt_A','opt_B'])
        for p,(n,m,expected) in PANELS.items():
            file = root/'data/matrices'/f'{p}.csv'
            names,rows = table(file,n,m)
            manifest['matrices'][p] = dict(path=str(file.relative_to(root)),sha256=digest(file),shape=[n,m])
            found = 0
            for i in range(100):
                name = f'{p}_{i:03d}'
                path = base/(name+'.json')
                j = json.loads(path.read_bytes())
                check(j['panel']==p and j['idx']==i,name)
                ts = [c for c in j['cases'] if c['d']==2]
                check(len(ts)==1 and type(ts[0]['positive'])==bool,name+' case')
                t = ts[0]
                rec = dict(pair=name,path=str(path.relative_to(root)),sha256=digest(path),
                           positive=t['positive'],cols=j['cols'],labels=[names[c] for c in j['cols']])
                manifest['records'].append(rec)
                if not t['positive']:
                    continue
                try:
                    counts,low,rewards = verify_pair(rows,j['cols'],t)
                except ValueError as err:
                    raise ValueError(name) from err
                found += 1
                pairs[name] = rewards
                size = len(t['left'])
                rec.update(n=size,all_success=low,prior=str(max(sum(v) for v in rewards)/2))
                for mask,x,y in zip(ACT,*counts):
                    writer.writerow([name,mask,x,y,size,t['opt1'],t['opt2']])
            check(found==expected,p+' count')
    check(len(pairs)==388,'pair count')
    (out/'manifest.json').write_text(json.dumps(manifest,indent=1)+'\n')
    return pairs
