import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch
from math import sqrt
import numpy as np
mpl.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','pdf.fonttype':42})
navy='#122F40'; teal='#096A65'; rust='#AC4821'; grey='#516779'; pale='#E2F3EF';blue='#EFF4F9'
def text(x,y,s,c=navy,z=10,w='normal',align='center'):
    ax.text(x,y,s,color=c,ha=align,va='center',size=z,weight=w)
def box(x,y,w,h,fc,c):
    ax.add_patch(FancyBboxPatch((x-w/2,y-h/2),w,h,facecolor=fc,edgecolor=c,lw=1.1,boxstyle='round,pad=.025,rounding_size=.08'))
def line(u,v,c=teal,width=1.3):
    ax.plot([u[0],v[0]],[u[1],v[1]],c=c,lw=width,zorder=-1)
def canvas(h):
    f,ax=plt.subplots(figsize=(7,h));ax.set(xlim=(0,7),ylim=(0,h));ax.axis('off')
    f.subplots_adjust(0,0,1,1)
    return f,ax
f,ax=canvas(2.72)
coords=[(1.85,2.19),(.84,.58),(2.86,.58)]
for i,v in enumerate(coords):line(v,coords[(i+1)%3],teal,2.2)
for (x,y),n in zip(coords,'ABC'):
    box(x,y,1.30,.80,'white',teal);text(x,y+.2,'Lab '+n,teal,10,'bold')
    for d,t in [(-.30,'rule'),(.30,'record')]:
        box(x+d,y-.12,.47,.23,blue,'none')
        text(x+d,y-.12,t,navy,8)
text(1.85,1.12,'same pair law',teal,8.4,'bold')
ax.plot([3.78,3.78],[.18,2.54],lw=.8,c='#CBDAE3')
text(4.12,2.42,'ALLOWED RECORDS',rust,10,'bold','left')
text(4.12,2.12,'One symbol per lab',grey,10,'normal','left')
for j,s in enumerate(['000','111','201','301','120','130','012','013']):
    x=4.59+(j%2)*1.27;y=1.68-.399*(j//2)
    box(x,y,.91,.28,blue if j<2 else pale,'none')
    text(x,y,'  '.join(s),navy if j<2 else teal,10,'bold')
f.savefig('triangle.pdf');plt.close(f)
f,ax=plt.subplots(figsize=(6.8,2.68));f.subplots_adjust(.14,.24,.96,.93)
x=np.array([.5,.25,.1,.05,.01,.001,.0001])
y=np.array([.036303415,.0216164505,.0092175273,.0046917163,.0009509846,9.53762e-5,9.5404e-6])
ax.loglog(x,y,'o-',c=teal,lw=2,ms=4.6,label='Computed gap')
ax.loglog(x,x*(1-x)/40,'--',c=rust,lw=1.4,label='Proved lower bound')
ax.set_xlabel('Smallest option probability');ax.set_ylabel('Energy gap')
ax.spines[['top','right']].set_visible(False);ax.grid(axis='y',color='#D9E2E8',lw=.55)
ax.tick_params(colors=grey,labelsize=9);ax.legend(loc='upper left',fontsize=9,frameon=False)
f.savefig('gap.pdf');plt.close(f)
