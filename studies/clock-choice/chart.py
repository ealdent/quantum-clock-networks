"""Limiting quadratures, fluctuation and invariant mean."""
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
teal="#076B66"; rust="#A54828"; ink="#162F42"; muted="#496074"
mpl.rcParams.update({'font.size':9.5,"font.family":"DejaVu Sans","text.color":ink,
 "axes.labelcolor":muted,'xtick.color':ink,'ytick.color':ink,"axes.spines.top":False,
 "axes.spines.right":False,"axes.edgecolor":"#c6cdd1","pdf.fonttype":42})
fig,(ax,b)=plt.subplots(1,2,figsize=(7.0,2.6),layout='constrained',width_ratios=[1.36,1])
t=np.linspace(-np.pi/2,3*np.pi/2,501)
ax.axvspan(-.5,.5,color="#eef6f5"); ax.plot(t/np.pi,.8*np.sin(t),lw=2.5,color=teal)
ax.plot(t/np.pi,t*0,c=rust,lw=2,ls=(0,(4,2)))
ax.set(xlim=(-.5,1.5),ylim=(-1.,1.),xticks=[-.5,0,.5,1,1.5],xticklabels=['−π/2','0','π/2','π','3π/2'],yticks=[-.8,0,.8],xlabel='Reported phase')
ax.text(.73,.69,'Original',color=teal,ha='left')
ax.text(.57,.09,'Rephased',color=rust)
ax.set_title("Mean of the same record",loc='left',weight='bold')
for a in [ax,b]: a.tick_params(length=0,pad=5)
b.set_title('Where the signal went',loc='left',weight='bold')
b.barh([2+.15,1+.15,.15],[.8,0,.128],height=.22,color=teal)
b.barh([2-.15,1-.15,-.15],[0,.8,.128],height=.22,color=rust)
b.set(yticks=[2,1,0],yticklabels=['End contrast','Spread at 0','Witness J'],xlim=(0,1),xticks=[0,.4,.8],ylim=(-.52,2.52))
for i,x in [(2.15,.8),(.85,.8),(.15,.128),(-.15,.128)]: b.text(x+.03,i,str(x),va='center',fontsize=8.5)
b.set_xlabel('Large-system limit')
fig.savefig('contrast.pdf')
