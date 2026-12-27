import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from model import *
teal='#056E66';rust='#AA492B';ink='#152F41';slate='#496276';sand='#E8EEEE'
mpl.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'text.color':ink,'axes.labelcolor':ink,'xtick.color':slate,'ytick.color':slate,'axes.edgecolor':'#bccace','pdf.fonttype':42})
def new(w=7.2,h=2.9):
    f,ax=plt.subplots(1,2,figsize=(w,h),layout='constrained')
    for a in ax:
        a.grid(axis='y',color=sand,linewidth=.8)
        a.set_axisbelow(True)
        a.tick_params(length=0,pad=5)
    return f,ax
def title(a,s):
    a.set_title(s,loc='left',fontsize=11,pad=10,weight='bold',color=ink)
f,(a,b)=new(h=2.82)
u=np.linspace(-.5,1.5,421)
for m,c,l in [(.8,teal,'+'),(-.8,rust,'−')]:
    p=(1+m*np.sin(u*np.pi))/2
    a.plot(u,purepair(p),lw=2.6,color=c,label='Branch '+l)
a.axvspan(-.5,.5,alpha=.08,color=teal)
a.set(ylim=(0,1),xlim=(-.5,1.5),xticks=[-.5,0,.5,1,1.5],xticklabels=['−π/2','0','π/2','π','3π/2'],xlabel='Internal clock phase',ylabel='Bits per pair')
a.legend(loc='upper right',frameon=False,ncol=2,fontsize=8.5,handlelength=1.1,columnspacing=1.,bbox_to_anchor=(1.03,1.07))
title(a,'Entanglement over one cycle')
gs=np.linspace(.25,1.5,182)
for n,c in [(31,'#AB8375'),(301,'#368987')]:
    b.plot(gs,[spin(n,g)['a'] for g in gs],label=f'N = {n}',c=c,lw=1.9)
b.plot(gs,np.sqrt(np.maximum(1-gs**2,0)),c=ink,lw=1.8,ls='--',label='Limit')
b.set(xlim=(.25,1.5),ylim=(-.02,1.02),xticks=[.25,.5,.75,1,1.25,1.5],xlabel='Transverse field g',ylabel='Branch magnetization')
b.legend(frameon=False,fontsize=8.5,loc='upper right')
title(b,'Where the difference survives')
f.savefig('order.pdf');plt.close(f)
f,(a,b)=new(h=2.75)
for g,c in [(.65,teal),(1.,rust),(1.3,slate)]:
    _,y,p,_=magnet(201,g)
    a.plot(np.r_[-y,y[::-1]],np.r_[p,p[::-1]]/2,label=f'g = {g:g}',lw=2,color=c)
a.set(xlabel='Normalized magnetization',ylabel='Probability per value',xlim=(-1,1),ylim=(0,None))
a.legend(frameon=False,fontsize=8,loc='upper right',bbox_to_anchor=(1.04,1.06))
title(a,'Full state at N = 201')
for n,c in [(101,slate),(1001,rust),(10001,teal)]:
    _,y,p,_=magnet(n,1.)
    u=y*n**(1/3)
    b.plot(np.r_[-u,u[::-1]],np.r_[p,p[::-1]]*n**(2/3)/4,label=f'N = {n}',lw=1.9,c=c)
b.set(xlabel=r'Scaled magnetization $N^{1/3} y$',ylabel='Density',xlim=(-3.5,3.5),ylim=(0,None))
b.legend(loc='upper left',frameon=False,fontsize=8,bbox_to_anchor=(-.06,1.04))
title(b,'Critical distribution')
f.savefig('transition.pdf');plt.close(f)
f,(a,b)=new(h=2.5)
t=np.linspace(0,2*np.pi,600)
for c,s in [(teal,1),(rust,-1)]:
    a.plot(t/np.pi,s*np.sin(t),lw=2.2,color=c)
    b.plot(t/np.pi,s*np.sin(2*t),lw=2.2,color=c)
a.plot(t/np.pi,np.sin(t+np.pi),lw=1.8,color=ink,ls='--')
b.plot(t/np.pi,np.sin(2*(t+np.pi)),lw=1.8,color=ink,ls='--')
for ax in (a,b):
    ax.set(xlabel='Clock phase',xlim=(0,2),ylim=(-1.07,1.07),xticks=[0,.5,1,1.5,2],xticklabels=['0','π/2','π','3π/2','2π'],yticks=[-1,0,1])
a.set_ylabel('Scaled signal')
title(a,'A half-turn matches frequency 1')
title(b,'It fails at frequency 2')
f.savefig('resonance.pdf');plt.close(f)
