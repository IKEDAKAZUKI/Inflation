"""Plot the five-panel finite-turn figure from reproducible numerical data."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from finite_turn_transfer import turn, ROOT

plt.rcParams.update({'font.family':'serif','font.serif':['DejaVu Serif'],
    'mathtext.fontset':'cm','font.size':9,'axes.labelsize':9,
    'legend.fontsize':8,'axes.linewidth':.7,'hatch.linewidth':.45,
    'xtick.labelsize':8,'ytick.labelsize':8,'pdf.fonttype':42})
d=np.load(ROOT/'finite_turn_lines.npz')
g=np.load(ROOT/'finite_turn_grid.npz')
report=json.loads((ROOT/'finite_turn_summary.json').read_text())
n=d['N']; tau=d['tau']; n1,n2=report['tau_zero_times']
fig=plt.figure(figsize=(7.1,6.4))
gs=GridSpec(3,2,figure=fig,height_ratios=[1,1,1.02],hspace=.56,wspace=.52)
a=fig.add_subplot(gs[0,0]); b=fig.add_subplot(gs[0,1])
c=fig.add_subplot(gs[1,0]); dd=fig.add_subplot(gs[1,1]); e=fig.add_subplot(gs[2,:])
for label,ax in zip('abcde',[a,b,c,dd,e]):
    ax.text(-.17 if ax is not e else -.068,1.055,f'({label})',
            transform=ax.transAxes,fontsize=10,va='bottom')
for ax in [a,b,c,e]:
    ax.set_xlim(-3,6)
    ax.set_xticks([-3,0,3,6])
    ax.set_xlabel(r'e-fold $N$')

r=turn(n)
a.plot(n,r,c='#2166ac',lw=1.5,label=r'$r=2\omega_{\rm turn}/H$')
a.plot(n,np.sqrt(.5**2+r**2),'--',c='#b65a08',lw=1.5,label=r'$M_s/H$')
a.set_ylabel(r'$r,\ M_s/H$')
a.set_ylim(-.02,1.45)
a.set_yticks([0,.5,1])
a.legend(frameon=False,loc='upper right')

b.axvspan(n1,n2,color='.9',lw=0)
b.plot(n,tau,c='#2166ac',lw=1.4,label=r'$\tau=\det X$')
b.axhline(0,c='#2166ac',lw=.6)
b.set_ylabel(r'response determinant $\tau$',color='black')
b.tick_params(axis='y',colors='black')
b.set_ylim(-.18,1.05)
b.set_yticks([0,.5,1])
b.text((n1+n2)/2,.09,'EB',ha='center',fontsize=8)
bb=b.twinx()
bb.plot(n,d['purity_reference'],':',c='k',lw=2,
        label=r'purity of $\rho_S^{\rm ref}(N)$')
bb.plot(n,d['purity_channel'],'--',c='#a61b29',lw=.9,
        label=r'purity of $\Phi_N[\rho_S^{\rm ref}(N_\Lambda)]$')
bb.set_ylim(.36,1.03)
bb.set_yticks([.4,.7,1.])
bb.set_ylabel(r'curvature purity $\gamma_S$',color='black')
bb.tick_params(axis='y',colors='black')
handles_b,labels_b=b.get_legend_handles_labels()
handles_bb,labels_bb=bb.get_legend_handles_labels()
bb.legend(handles_b+handles_bb,labels_b+labels_bb,frameon=False,
          loc='upper right',fontsize=6.8,handlelength=2.0,
          labelspacing=.35,borderaxespad=.35)

c.axvspan(n1,n2,color='.9',lw=0)
for key,lab,col,style in [('E_SR_n0.2','0.2','#2166ac','-'),
                         ('E_SR_n1','1','#b65a08','--'),
                         ('E_SR_n10','10','#377442','-.')]:
    c.plot(n,d[key],style,c=col,lw=1.4,label=rf'$n={lab}$')
c.set_ylabel(r'$E_{\mathcal{N}}(S:R)$')
c.set_ylim(-.05,3.95)
c.set_yticks([0,1,2,3])
c.legend(frameon=False,loc='upper right')

rr,mm,val=g['r0'],g['mass'],g['values']
tf,nsc,en=val[:,:,0],val[:,:,1],val[:,:,2]
im=dd.pcolormesh(rr,mm,en,cmap='viridis',vmin=0,vmax=1,
                 shading='gouraud',rasterized=True)
dd.contour(rr,mm,tf,levels=[0],colors='w',linewidths=1.1)
dd.contour(rr,mm,en,levels=[.1],colors='w',linewidths=1.1,linestyles='--')
hc=dd.contourf(rr,mm,(nsc<2).astype(float),levels=[.5,1.5],colors='none',hatches=['///'])
hc.set_edgecolor('white')
hc.set_linewidth(0)
dd.plot([1.2],[.5],marker='*',markersize=9,mfc='none',mec='w',mew=1,ls='none')
dd.set_xlabel(r'peak coupling $r_0$')
dd.set_ylabel(r'$m_{\rm bare}/H$')
dd.set_xticks([.8,1.2,1.6]); dd.set_yticks([.3,.5,.7])
cb=fig.colorbar(im,ax=dd,pad=.025,ticks=[0,.5,1.])
cb.ax.set_ylabel(r'late $E_{\mathcal{N}}(S:R)$, $n=1$',fontsize=8)
cb.ax.tick_params(labelsize=8)

e.axvspan(n1,n2,color='.9',lw=0)
e.plot(n,d['E_SR_n0.2'],c='#2166ac',lw=1.8,label=r'curvature and reference $S:R$')
e.plot(n,d['E_ER'],c='#b65a08',lw=1.8,label=r'entropy and reference $E:R$')
e.plot(n,d['E_SER'],'--',c='.25',lw=1.3,label=r'both sectors and reference $SE:R$')
pairwise_sum=d['E_SR_n0.2']+d['E_ER']
e.plot(n,pairwise_sum,'-.',c='#756bb1',lw=1.3,
       label=r'pairwise sum $E_{\mathcal{N}}(S:R)+E_{\mathcal{N}}(E:R)$')
e.set_ylabel(r'$E_{\mathcal{N}}$ at $n=0.2$')
e.set_ylim(-.025,1.10)
e.set_yticks([0,.2,.4,.6,.8,1.])
e.legend(frameon=False,loc='upper right',fontsize=7.5,bbox_to_anchor=(.84,.79),
         handlelength=2.7,labelspacing=.25)
e.annotate(f'{d["E_SER"][-1]:.3f}',xy=(n[-1],d['E_SER'][-1]),
           xytext=(-9,5),textcoords='offset points',ha='right',va='bottom',
           fontsize=8,color='black')
e.annotate(f'{pairwise_sum[-1]:.3f}',xy=(n[-1],pairwise_sum[-1]),
           xytext=(-9,5),textcoords='offset points',ha='right',va='bottom',
           fontsize=8,color='black')
e.text((n1+n2)/2,.05,'curvature EB',ha='center',fontsize=8)
fig.subplots_adjust(left=.10,right=.91,top=.945,bottom=.075)
REPOSITORY = ROOT.parents[1]
PAPER_FIGURES = REPOSITORY / 'paper' / 'figures'
WEB_FIGURES = REPOSITORY / 'docs' / 'figures'
PAPER_FIGURES.mkdir(parents=True, exist_ok=True)
WEB_FIGURES.mkdir(parents=True, exist_ok=True)
fig.savefig(PAPER_FIGURES/'finite_turn.pdf',dpi=300)
fig.savefig(WEB_FIGURES/'finite_turn.png',dpi=180)
print(PAPER_FIGURES/'finite_turn.pdf')
