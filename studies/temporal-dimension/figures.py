import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle, Circle
mpl.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','pdf.fonttype':42})
ink='#162f42'; sea='#096a65'; red='#a54828'; gray='#496074'; pale='#e1f1ef'; sand='#fbeee5'
def canvas(name,h):
    f,ax=plt.subplots(figsize=(7,h)); ax.set(xlim=(0,7),ylim=(0,h));ax.axis('off')
    f.subplots_adjust(0,0,1,1)
    return f,ax
def label(x,y,t,c=ink,z=10,w='normal',ha='center'):
    ax.text(x,y,t,color=c,ha=ha,va='center',size=z,weight=w)
def arrow(x,y,u,v,c=ink,w=1.5):
    ax.add_patch(FancyArrowPatch((x,y),(u,v),arrowstyle='-|>',mutation_scale=12,lw=w,color=c))
f,ax=canvas('split',2.42)
for i,t in enumerate(['On a path','On a surface','In a volume']):
    m=i*2.4+1.1
    label(m,2.23,t,ink,11,'bold')
    k=['dimension ≥ 0','dimension ≥ 1','dimension ≥ 2'][i]
    label(m,.20,k,sea,10,'bold')
    if i==0:
        ax.plot([.13,m,2.07],[1.24,1.24,1.24],lw=2,c=ink)
        ax.scatter([m],[1.24],s=135,color=sea,zorder=5)
    if i==1:
        y=np.linspace(.6,1.87,100);x=m+.11*np.sin(5*y)
        ax.fill_betweenx(y,m-.94,x,color=pale);ax.fill_betweenx(y,x,m+.94,color=sand)
        ax.add_patch(Rectangle((m-.94,.60),1.88,1.27,color=gray,fill=False))
        ax.plot(x,y,c=sea,lw=3)
    if i==2:
        p=m-.94;q=m+.57
        for j in (0,.35):
            ax.add_patch(Rectangle((p+j,.54+j),q-p,1.02,color=gray,fill=False,lw=.85))
        for a in (p,q):
            for b in (.54,1.56):ax.plot([a,a+.35],[b,b+.35],c=gray,lw=.85)
        ax.fill([m-.18,m-.18,m+.17,m+.17],[.54,1.56,1.91,.89],color=sea,alpha=.77)
    arrow(m-.80,1.22,m-.29,1.22,red);arrow(m+.29,1.22,m+.80,1.22,red)
f.savefig('split.pdf');plt.close(f)
f,ax=canvas('held',1.71)
labels='DBFAEC';k=np.array([.9,.8,.75,2/3,5/6]);x=np.cumsum(np.r_[0,-np.log(k)]);x=.38+6.24*x/x.max()
for a,b,t in zip(x,x[1:],['9/10','4/5','3/4','2/3','5/6']):
    ax.plot([a,b],[.77,.77],color=ink,lw=1.2);label((a+b)/2,.40,t,gray,9)
for a,l in zip(x,labels):
    ax.add_patch(Circle((a,.77),.165,color=sea,zorder=3));ax.text(a,.77,l,ha='center',va='center',color='white',weight='bold',zorder=4)
arrow(.20,1.31,6.8,1.31,red,1.3);arrow(6.8,.085,.20,.085,red,1.3)
label(3.48,1.57,'Two orientations agree with every measured correlation',ink,11,'bold')
f.savefig('held.pdf');plt.close(f)
f,ax=canvas('seam',2.45)
u=np.linspace(.01,2*np.pi-.01,300)
ax.plot(1.06+.79*np.cos(u),1.26+.79*np.sin(u),color=sea,lw=2)
for t,s in [(.45,'A'),(2.1,'B'),(3.7,'C'),(5.68,'D')]:
    ax.scatter(1.06+.79*np.cos(t),1.26+.79*np.sin(t),s=32,color=sea,zorder=3)
    label(1.06+1.03*np.cos(t),1.26+1.03*np.sin(t),s,ink,10,'bold')
ax.scatter(1.85,1.26,s=70,facecolor='white',edgecolor=red,zorder=4)
label(2.42,1.26,'seam',red,10,'bold')
for t in [1.0,3.0,4.6]:
    arrow(1.06+.79*np.cos(t),1.26+.79*np.sin(t),1.06+.79*np.cos(t+.36),1.26+.79*np.sin(t+.36),sea)
ax.plot([3.03,6.62],[.49,2.00],c=sea,lw=2)
for a in [3.03,6.62]:
    ax.plot([a,a],[.49,2.00],color=red,lw=2.4)
    label(a,.26,'same point',red,9)
for t,s in [(.45,'A'),(2.1,'B'),(3.7,'C'),(5.68,'D')]:
    x=3.03+3.59*t/(2*np.pi);y=.49+1.51*t/(2*np.pi)
    ax.scatter(x,y,s=28,color=sea,zorder=3);label(x,y+.20,s,ink,10,'bold')
label(4.77,2.25,'A scalar must jump at the seam',ink,10,'bold')
f.savefig('seam.pdf');plt.close(f)
f,ax=canvas('bias',2.26)
n=9
x=.56+.735*np.arange(n); y=1.11
label(3.5,2.05,'Which way do the consistent assignments point?',ink,11,'bold')
ax.plot([x[0]-.4,x[-1]+.4],[y,y],lw=1.5,c='#ccd6d8',ls='--')
for a in x:
    ax.add_patch(Circle((a,y),.105,color=ink,zorder=3))
for i,(u,v) in enumerate(zip(x,x[1:]),1):
    r=(2*i-n)/(n+1);left=r<0
    a=u+.107; b=v-.107
    arrow(b if left else a,y,a if left else b,y,sea if left else red,1+abs(r)*3)
    label((u+v)/2,y+.34,('%.1f'%abs(r)),sea if left else red,9,'bold')
for a in [x[0]-.4,x[-1]+.4]:
    ax.scatter(a,y,marker='s',s=50,facecolor='white',edgecolor=gray,zorder=3)
label(x[0],.63,'loose port',gray,9);label(x[-1],.63,'loose port',gray,9)
label(3.50,.26,'Net bias = fraction pointing one way minus fraction pointing the other',ink,9.5)
f.savefig('bias.pdf');plt.close(f)
