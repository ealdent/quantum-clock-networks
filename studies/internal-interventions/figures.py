"""Rebuild both vector illustrations for the note with matplotlib."""
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np
from pathlib import Path
import os
os.chdir(Path(__file__).resolve().parent)
colors=['#13354a','#027366','#b54a24','#53728a']
navy,green,red,slate=colors
mpl.rcParams.update({'font.size':10,'text.color':navy,'axes.labelcolor':navy,
 'xtick.color':slate,'ytick.color':slate,'pdf.fonttype':42,
 'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#bccbd1'})
fig,axs=plt.subplots(1,3,figsize=(8.7,2.3))
for k,ax in enumerate(axs):
    ax.axis('off');ax.set(xlim=(-1.4,1.4),ylim=(-1.48,1.65),aspect='equal')
    pos=np.array([[-.83,-.52],[0,.68],[.83,-.52]])
    cc=red if k==2 else green
    for i,j in [(0,1),(1,2),((2,0) if k==2 else (0,2))]:
        ax.add_patch(FancyArrowPatch(pos[i],pos[j],arrowstyle=('-|>' if k else '-'),mutation_scale=15,shrinkA=15,shrinkB=15,lw=1.8,color=cc if k else slate))
    for i,(x,y) in enumerate(pos):
        ax.scatter([x],[y],s=510,facecolors='white',edgecolors=navy,lw=1.4,zorder=3)
        ax.text(x,y,'ABC'[i],weight='bold',ha='center',va='center',zorder=4)
    ax.text(0,1.38,['Physical contacts','Acyclic response','Cyclic response'][k],ha='center',weight='bold',fontsize=11)
    ax.text(0,-1.18,['Who can interact?','One solution  /  000','Two solutions  /  000, 111'][k],ha='center',color=cc if k else slate,fontsize=10)
fig.tight_layout(pad=.1)
fig.savefig('contacts.pdf',bbox_inches='tight',pad_inches=.01)
plt.close()
fig,(a,b)=plt.subplots(1,2,figsize=(8.7,3.0))
for j,q in enumerate([.5,.8,.95]):
    m=np.arange(2,21)
    a.semilogy(m,q**m,c=colors[j],lw=2,label=f'q = {q:g}')
a.set(xticks=[2,6,10,14,18],xlabel='Sites in a simple directed loop',ylabel='Excess odds  D',title='Loop visibility')
a.legend(frameon=False,fontsize=9,loc='lower left')
x=np.linspace(.60,3.6,300)
for j,n in enumerate([12,60,300]):
    t=n+1; d=x
    z=np.ones_like(d);v=0;r=0
    for i in range(n):
        z,v,r=z+v+r,(d/t)*z,2*(d/t)*v+d*r
    rr=2*d**n/t**2/(z+v+r)
    b.plot(x,.5*rr*(n/t)**(n-2),lw=1.8,c=colors[j],label=f'n = {n}')
b.plot(x,.5/np.e*np.maximum(0,1-1/x)**2,lw=1.6,color='#161b21',ls='--',label='limit')
b.set(xticks=[1,1.5,2,2.5,3,3.5],xlabel='Scaled activation  d',ylabel='Unfiltered directional response',title='End-to-end transmission')
b.legend(frameon=False,fontsize=9,loc='upper left')
for ax in [a,b]:
    ax.grid(axis='y',alpha=.15)
    ax.set_title(ax.get_title(),fontsize=11,weight='bold',color=navy,pad=9)
fig.tight_layout(pad=.7,w_pad=2.5)
fig.savefig('signals.pdf',bbox_inches='tight',pad_inches=.04)
