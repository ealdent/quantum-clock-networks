"""Rebuild the two comparison figures using matplotlib."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path
root=Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,'axes.spines.bottom':False,'axes.labelcolor':'#122c42','xtick.color':'#122c42','ytick.color':'#122c42','text.color':'#122c42','pdf.fonttype':42})
teal='#006D70'; orange='#A3402B'
f,a=plt.subplots(figsize=(6.4,1.54))
data=[3,4,5,6]
a.barh(range(4),[3]*4,color='#A4CACB',height=.68,label='Unrestricted')
a.barh(range(4),np.array(data)-3,left=[3]*4,color=teal,height=.68,label='Extra with phase covariance')
for j,v in enumerate(data): a.text(v+.1,j,f'{v} copies',va='center',fontsize=9.2)
a.set_yticks(range(4),['1, 1, 1','1, 2, 2','1, 1, 2','1, 1, 3'])
a.set_ylabel('Edge gaps',fontsize=9,labelpad=9)
a.set_xticks([]); a.set_xlim(0,7.25); a.invert_yaxis()
a.tick_params(length=0)
a.legend(loc='lower left',bbox_to_anchor=(0,1.01),frameon=False,ncol=2,borderaxespad=0)
f.subplots_adjust(left=.145,right=.98,top=.78,bottom=.02)
f.savefig(root/'gaps.pdf'); plt.close(f)
f,a=plt.subplots(figsize=(6.3,2.05))
n=np.array([2,3,4,6,8,12,16,24,32,48,64])
limit=50+100/np.pi
ceil=50+50/(n*np.sin(np.pi/(2*n)))
a.set_xscale('log',base=2)
a.fill_between(n,limit,ceil,color='#DCEEEB')
a.plot(n,ceil,color=teal,marker='o',ms=4,lw=1.7)
a.axhline(limit,color=orange,ls='--',lw=1.6)
a.text(3.2,84.18,'Upper bound with entanglement allowed',color=teal,fontsize=9)
a.text(4.1,81.2,'Separable ceiling and limiting optimum  ·  81.83%',color=orange,fontsize=9)
a.set_ylim(80.9,85.84)
a.set_yticks([82,83,84,85],['82%','83%','84%','85%'])
a.set_xticks([2,4,8,16,32,64],['2','4','8','16','32','64'])
a.set_xlabel('Number of readers',fontsize=9)
a.tick_params(length=0); a.grid(axis='y',color='#E0EBEF',lw=.5);a.set_axisbelow(True)
f.subplots_adjust(left=.085,bottom=.26,right=.98,top=.97)
f.savefig(root/'agreement.pdf');plt.close(f)
