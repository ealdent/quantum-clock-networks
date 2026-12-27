import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch,Circle,FancyBboxPatch
from math import sqrt
import numpy as np
mpl.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','pdf.fonttype':42})
ink='#162f42'; sea='#096a65'; red='#a54828'; gray='#496074'; pale='#e1f1ef'; sand='#fbeee5'
def canvas(h):
    f,ax=plt.subplots(figsize=(7,h)); ax.set(xlim=(0,7),ylim=(0,h));ax.axis('off')
    f.subplots_adjust(0,0,1,1)
    return f,ax
def label(x,y,t,c=ink,z=10,w='normal',ha='center'):
    ax.text(x,y,t,color=c,ha=ha,va='center',size=z,weight=w)
def arrow(x,y,u,v,c=ink,w=1.5):
    ax.add_patch(FancyArrowPatch((x,y),(u,v),arrowstyle='-|>',mutation_scale=15,lw=w,color=c,shrinkA=1,shrinkB=1))
def box(x,y,w,h,t,c,p,z=10):
    ax.add_patch(FancyBboxPatch((x-w/2,y-h/2),w,h,facecolor=p,edgecolor=c,lw=1,boxstyle='round,pad=.025,rounding_size=.055'))
    label(x,y,t,c,z,'bold')
f,ax=canvas(2.24)
for i,t in enumerate(['A','B','C']):
    x=1.02+2.48*i
    label(x,2.04,'Lab '+t,ink,11,'bold')
    box(x,1.54,1.68,.44,['a','a, b','b, c'][i],ink,'#f1f5f8',12)
    if i<2:ax.plot([x+.87,x+1.61],[1.54,1.54],color=gray,lw=1.4,ls=(0,(2,2)))
    box(x,.68,1.68,.51,['choose a','read a, choose b','read b, choose c'][i],sea,pale,9.8)
    if i<2:arrow(x+.9,.68,x+1.57,.68,red,1.75)
label(3.5,.132,'One independent binary choice per lab forces this order.',gray,10)
f.savefig('reading.pdf');plt.close(f)
f,ax=canvas(2.47)
for i,t in enumerate(['Two disjoint pairs','Four overlapping pairs']):
    x=.28+3.46*i
    label(x+1.46,2.27,t,ink,11,'bold')
    for a in range(4):
        u=x+.53+.62*a
        for j in range(2):
            b=2*(a//2)+j if not i else (a+j)%4
            ax.plot([u,x+.53+.62*b],[1.73,.70],color=[sea,red][i],lw=1.5,zorder=1)
    for j in range(4):
        for r in [1.73,.7]:
            u=x+.53+.62*j
            ax.scatter([u],[r],s=185,color=ink,zorder=2)
            ax.text(u,r,str(j),fontsize=9,ha='center',va='center',color='white',zorder=3)
    label(x+.048,1.73,'A',gray);label(x+.048,.70,'B',gray)
    label(x+1.46,.205,['B can recover its memory','B cannot identify the pair'][i],[sea,red][i],10,'bold')
f.savefig('contexts.pdf');plt.close(f)
f,ax=plt.subplots(figsize=(6.9,2.35));f.subplots_adjust(.09,.21,.98,.96)
r=np.array([1,8,64,512,4096]);lo=[.0026,.2921,.687,.8803,.9572];hi=[5.8988,2.2694,1.3842,1.1272,1.0442]
a=np.arange(5)
ax.fill_between(a,lo,hi,color=pale)
ax.plot(a,hi,color=sea,marker='o',lw=1.75,ms=4);ax.plot(a,lo,color=sea,marker='o',lw=1.75,ms=4)
ax.axhline(1,ls='--',color=red,lw=1)
ax.set_xticks(a,list(map(str,r)));ax.set_xlabel('States per record pattern',color=ink,labelpad=1)
ax.set_ylabel('Probability / uniform',fontsize=9,color=ink);ax.set_ylim(-.1,6.35)
ax.text(1.42,4.62,'Median extrema over 2,000 random states',color=ink,fontsize=9.5)
ax.spines[['top','right']].set_visible(False);ax.tick_params(colors=gray,labelsize=9,length=2)
f.savefig('typical.pdf');plt.close(f)
