"""Rebuild the vector figures with matplotlib. All numbers follow the displayed formulas."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
import numpy as np
from math import factorial
from pathlib import Path

plt.rcParams.update({'font.family':'DejaVu Sans','pdf.fonttype':42})
ink='#162F42'; teal='#096A65'; orange='#A54828'; gray='#CBD9DF'; muted='#496074'

def canvas(width,height):
    f=plt.figure(figsize=(width,height))
    ax=f.add_axes([0,0,1,1], xlim=(0,width), ylim=(0,height))
    ax.set_aspect('equal')
    ax.axis('off')
    return f,ax

def save(f,name):
    f.savefig(Path(__file__).parent/(name+'.pdf'),bbox_inches=None)
    plt.close(f)

def square():
    f,ax=canvas(7.5,2.76)
    for z,walk,col,title in [(1.84,[0,1,2,3],teal,'A, then B'),(5.66,[0,3,2,1],orange,'B, then A')]:
        v=[(z,2.18),(z+.96,1.28),(z,.38),(z-.96,1.28)]
        for i in range(4):
            p,q=v[i],v[(i+1)%4]
            ax.plot([p[0],q[0]],[p[1],q[1]],color=gray,lw=2,ls='--')
        for j,(a,b) in enumerate(zip(walk,walk[1:])):
            ax.add_patch(FancyArrowPatch(v[a],v[b],arrowstyle='-|>',mutation_scale=13,
                                        color=col,linewidth=2.0,shrinkA=9,shrinkB=9,zorder=4))
        for i,(x,y) in enumerate(v):
            ax.add_patch(Circle((x,y),.135,facecolor=ink if i==0 else 'white',ec=ink,lw=1.1,zorder=5))
            ax.text(x,y,'r' if i==0 else 'uvw'[i-1],ha='center',va='center',color='white' if not i else ink,
                    fontsize=9,fontweight='bold',zorder=6)
        ax.text(z,2.59,title,ha='center',color=col,fontsize=11,fontweight='bold')
        for s,dx in [('A',.71),('B',-.71)]:
            ax.text(z+dx,.61,s,fontsize=12,color=ink,weight='bold',ha='center')
        ax.text(z,.05,'clockwise' if col==teal else 'counterclockwise',va='bottom',color=muted,fontsize=8,ha='center')
    ax.plot([3.75,3.75],[.13,2.55],color=gray,lw=.8)
    save(f,'square')
def gaps():
    f,(a,b)=plt.subplots(1,2,figsize=(7.75,2.45))
    f.subplots_adjust(wspace=.38,left=.07,right=.985,top=.8,bottom=.23)
    x=np.arange(3,31)
    y=(x-3)/(2*x-1)
    a.plot(x,y,'o-',color=teal,lw=1.7,ms=2.9)
    a.axhline(.5,ls='--',lw=1,color=orange)
    a.set_ylim(-.01,.55)
    a.set_yticks([0,.25,.5],['0','¼','½'])
    a.set_xticks([3,8,15,22,30])
    a.set_xlabel('Stations on the ring',fontsize=9,color=muted)
    a.set_title('Minimum conflicting fraction',color=ink,loc='left',fontsize=10,weight='bold',pad=10)
    n=np.arange(2,14)
    m=[(int(k)+1)*sum(factorial(k)//factorial(k-j) for j in range(k+1)) for k in n]
    b.semilogy(n,1/np.array(m),'o-',color=orange,ms=3,lw=1.7,label='equal routes')
    b.semilogy(n,1/(1+12*n*n),'o-',color=teal,ms=3,lw=1.7,label='weighted layers')
    b.set_xlabel('Events on the complete graph',fontsize=9,color=muted)
    b.set_xticks([2,4,6,8,10,12])
    b.set_yticks([1.e-1,1.e-4,1.e-7,1.e-10])
    b.set_title('Gap bounds in model units',color=ink,loc='left',fontsize=10,weight='bold',pad=10)
    b.text(7.35,.006,'lower, weighted',fontsize=8,color=teal)
    b.text(2.28,3.e-9,'upper, equal',fontsize=8,color=orange)
    for ax in (a,b):
        ax.spines[['top','right']].set_visible(False)
        ax.spines[['bottom','left']].set_color(gray)
        ax.tick_params(length=0,labelsize=8,colors=muted,pad=4)
        ax.grid(axis='y',color=gray,lw=.5)
        ax.set_axisbelow(True)
    save(f,'gaps')
if __name__=='__main__':
    square()
    gaps()
