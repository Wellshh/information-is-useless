"""Vector plates for a 7.05-inch measure (v2.1).
Upper row shows normalized gain, lower row isolates the sign of the BSC-BEC gap.
Each lower scale is local. All coordinates come from saved curves or exact envelopes."""
import json
import sys
from pathlib import Path
from e4 import CASES, check, read

out, phase4, figures = map(Path, sys.argv[1:])
curves=read(out/'curves.csv')
prior=read(out/'priors.csv')
roots={d['pair']:d for d in map(json.loads,(phase4/'roots.jsonl').read_text().splitlines())}
head=r"""\documentclass[tikz,border=2pt]{standalone}
\usepackage{amsmath}
\usepackage{newtxtext,newtxmath}
\definecolor{navy}{HTML}{1F4E79}
\definecolor{redx}{HTML}{B03A2E}
\definecolor{ink}{HTML}{1A1A1A}
\begin{document}
\begin{tikzpicture}[x=1cm,y=1cm,every node/.style={font=\fontsize{8}{9.2}\selectfont,inner sep=1pt,text=ink},
axis/.style={black!65,line width=.4pt},gridline/.style={black!17,line width=.35pt},
opt/.style={navy,line width=1.22pt},bs/.style={black,line width=.8pt,dash pattern=on 3.2pt off 1.6pt},
be/.style={redx,line width=.88pt},sy/.style={black!60,line width=1.1pt,dash pattern=on 1pt off 1.4pt}]
"""
tail=r"""\end{tikzpicture}
\end{document}
"""
def node(x,y,s,style=''):
    return fr'\node[{style}] at ({x:.4f},{y:.4f}) {{{s}}};'+'\n'
def line(x,y,z,w,style='axis'):
    return fr'\draw[{style}] ({x:.4f},{y:.4f})--({z:.4f},{w:.4f});'+'\n'
def legend(items,y):
    s=''
    for x,st,label in items:
        s+=line(x,y,x+.62,y,st)+node(x+.78,y,label,'anchor=west')
    return s
W=4.84
def graph(x0,y0,height,xmax,ymin,ymax,yticks,xticks,xname):
    X=lambda x:x0+x*W/xmax
    Y=lambda y:y0+height*(y-ymin)/(ymax-ymin)
    s=''
    for y,label in yticks:
        s+=line(X(0),Y(y),X(xmax),Y(y),'axis' if y==0 else 'gridline')
        s+=node(X(0)-.09,Y(y),label,'anchor=east')
    for x,label in xticks:
        s+=line(X(x),y0,X(x),y0-.06)+node(X(x),y0-.12,label,'anchor=north')
    s+=line(x0,y0,x0,y0+height)+line(x0,y0,x0+W,y0)
    s+=node(x0+W/2,y0-.66,xname)
    def path(points,style):
        coords=[]
        for x,y in points:
            if x>xmax+1e-10:continue
            check(ymin-1e-7<=y<=ymax+1e-7,'range '+str(y))
            pt=f'({X(x):.5f},{Y(y):.5f})'
            if not coords or coords[-1]!=pt:coords.append(pt)
        return r'\draw['+style+'] plot coordinates {'+' '.join(coords)+'};\n'
    return s,path,X,Y
ticks=[(0,'0'),(.25,'.25'),(.5,'.50'),(.75,'.75'),(1,'1')]
yt=[(0,'0'),(.5,'.5'),(1,'1')]
s=head+legend([(1.1,'opt',r'Optimal $V^*$'),(5,'sy',r'Symmetric $V_{\rm sym}$'),(9.8,'bs','BSC'),(13.25,'be','BEC')],8.52)
s+=node(8.35,7.97,r'\textit{Fraction of available coverage gain recovered}, $(V-F_0)/C$')
z=head+legend([(5.1,'opt',r'All signals $I_0^*$'),(10.3,'bs',r'BSC $I_0^{\rm BSC}$')],4.45)
z+=node(1.82,4.45,r'Zero-gain limit (bit)')
for j,p in enumerate(CASES):
    x=.5+j*5.91
    title=[r'(a) MBPP 20',r'(b) MBPP 26',r'(c) MBPP 53 (exploratory)'][j]
    a=[r for r in curves if r['pair']==p]
    s+=node(x+W/2,7.49,r'\textbf{'+title+'}')
    g,path,X,Y=graph(x,4.42,2.73,1,0,1,yt,ticks,r'$R$ (bit)')
    s+=g
    for k,sty in [('opt','opt'),('sym','sy'),('BEC','be'),('BSC','bs')]:
        s+=path([(float(r['R']),(float(r[k])-float(r['F0']))/(1-float(r['F0']))) for r in a],sty)
    unit=.0001 if j==1 else 1.
    scale=1000 if j==1 else 1
    ymax=[.05,3.,.15][j];ymin=[-.15,-1.5,-.15][j]
    yticks=[(ymin,f'${ymin:g}$'),(0,'0'),(ymax,f'${ymax:g}$')]
    xt=([(0,'0'),(.1,'.01'),(.3,'.09'),(.5,'.25'),(.7,'.49'),(1,'1')] if j==2 else ticks) if j!=1 else [(i/1e4,str(i)) for i in range(5)]
    g,path,X,Y=graph(x,.18,2.28,4*unit if j==1 else 1.,ymin,ymax,yticks,xt,
        r'$R$ ($10^{-4}$ bit)' if j==1 else (r'$R$ (bit, square-root spacing)' if j==2 else r'$R$ (bit)'))
    s+=g+node(x+W/2,2.88,r'BSC $-$ BEC ($10^{-3}$ pp)' if j==1 else r'BSC $-$ BEC (pp)')
    s+=path([(float(r['R'])**(.5 if j==2 else 1),scale*100*(float(r['BSC'])-float(r['BEC']))) for r in a],'opt')
    for root in roots[p]['roots']:
        xx=X(root['rate']**(.5 if j==2 else 1))
        s+=fr'\draw[redx,fill=white,line width=.9pt] ({xx:.5f},{Y(0):.5f}) circle (1.8pt);'+'\n'
    z+=node(x+W/2,3.87,r'\textbf{'+title+'}')
    g,path,X,Y=graph(x,.45,3,1,0,1,yt,ticks,r'Prior $\pi$')
    z+=g
    pr=[r for r in prior if r['pair']==p]
    for key,sty in [('I0','opt'),('I_BSC','bs')]:
        z+=path([(float(r['prior']),float(r[key])) for r in pr],sty)
    for r in pr:
        if r['kink']=='1':
            z+=fr"\draw[redx,fill=white,line width=.8pt] ({X(float(r['prior'])):.5f},.45) circle (1.6pt);"+'\n'
figures.mkdir()
for f,a in [('channels',s),('priors',z)]:
    (figures/(f+'.tex')).write_text((a+tail))
