"""Reproduce bandwidth.svg in the study directory from the analytical solutions."""
from html import escape
from pathlib import Path
from bandwidth import pi, np, solve, edges, Arc, zero

navy = '#162b41'
teal = '#006c72'
orange = '#b04712'
muted = '#4b5d70'
lines = '#d8e1e7'
out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1110" height="566" viewBox="0 0 1110 566" '
       'role="img" aria-labelledby="title desc">',
       '<title id="title">Perfectly distinguishable conditional states</title>',
       '<desc id="desc">The limiting conditional reading weight increases with width times duration, '
       'with flat intervals and short regions where approaching the boundary requires four energies. '
       'At a budget of 13.3981 the four optimal weights are 45.93, 45.93, 4.07 and 4.07 percent.</desc>',
       '<rect width="1110" height="566" fill="#fff"/>',
       '<g font-family="DejaVu Sans,Arial,sans-serif" stroke-linecap="round">']


def word(x, y, text, size=15, color=navy, anchor='start', bold=False):
    out.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" text-anchor="{anchor}" '
               f'font-size="{size}" font-weight="{700 if bold else 400}">{escape(text)}</text>')


def stroke(x,y,u,v,color=lines,width=1,dash=''):
    style = f' stroke-dasharray="{dash}"' if dash else ''
    out.append(f'<path d="M{x:.2f} {y:.2f}L{u:.2f} {v:.2f}" '
               f'stroke="{color}" stroke-width="{width}"{style}/>')


def dot(x,y,color,r=4):
    out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}"/>')


def X(w):
    return 82+590*(w/pi-1)/6


def Y(y):
    return 445-(y-.48)*1040


def section(a,b,color,width):
    x = np.linspace(a,b,int((b-a)*12)+13)
    z = [solve(t) for t in x]
    for t,p in zip(x,z):
        p.check(t)
    coords = ' '.join(f'{X(t):.2f},{Y(p.threshold):.2f}' for t,p in zip(x,z))
    out.append(f'<polyline points="{coords}" fill="none" stroke="{color}" '
               f'stroke-width="{width}" stroke-linejoin="round"/>')


word(42,43,'When can two readings give perfectly distinguishable states?',26,bold=True)
word(43,73,'β is the probability of the reading ray given that the state lies in the observer space.',17,muted)
word(83,124,'Upper limit on β,  Λ(W)',16,bold=True)
for f in (.5,.55,.6,.65,.7,.75):
    stroke(82,Y(f),672,Y(f))
    word(68,Y(f)+5,f'{f:.0%}',14,muted,'end')
for n in range(1,8):
    a = X(n*pi)
    stroke(a,449,a,455,muted,1.5)
    word(a,478,('' if n==1 else str(n))+'π',15,muted,'middle')
stroke(82,449,672,449,muted)
word(377,508,'Energy width × duration / ℏ   (radians)',16,navy,'middle')
word(377,540,'Perfect distinction requires β strictly below the curve.',14,muted,'middle')
start = 2*pi
section(pi,start,teal,5)
for i in (1,2):
    l,h,c,arc,_ = edges(i)
    section(start,l,navy,3)
    section(l,h,teal,6)
    section(h,c,orange,7)
    word((X(l)+X(h))/2,Y(arc.law().threshold)-15,
         f'{arc.law().threshold:.2%}',14,teal,'middle',True)
    start = c
section(start,7*pi,navy,3)
stroke(374,120,402,120,teal,5)
word(411,125,'Flat interval',14,teal)
stroke(526,120,554,120,orange,5)
word(563,125,'Four levels',14,orange)
word(176,234,'Impossible',17,muted,'middle')
word(528,397,'Possible',17,muted,'middle')
stroke(712,106,712,525,lines,1.5)
word(751,128,'Inside the first',21,bold=True)
word(751,155,'four-level interval',21,orange,bold=True)
z = Arc(1,zero(lambda v:v-Arc(1,v).u,0,pi/2)).law()
word(751,191,f'W = {max(z.x):.4f} radians',17)
word(751,216,f'Λ(W) = {z.threshold:.4%}',17)
word(751,265,'Optimal populations',15,bold=True)
stroke(756,449,1060,449,muted)
for j,(v,p) in enumerate(zip(z.x,z.q)):
    a = 778+258*v/max(z.x)
    h = 449-300*p
    stroke(a,h,a,449,orange,4)
    dot(a,h,orange,6)
    word(a,h-15,f'{p:.1%}',14,navy,'middle',True)
    word(a,476,['0','π','10.26','13.40'][j],14,muted,'middle')
word(906,505,'Relative energies × duration / ℏ',14,navy,'middle')
word(906,537,'Both small populations are required.',14,muted,'middle')
out.append('</g></svg>')
Path(__file__).resolve().parents[1].joinpath('bandwidth.svg').write_text('\n'.join(out)+'\n')
