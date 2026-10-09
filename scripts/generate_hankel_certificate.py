#!/usr/bin/env python3
"""Generate kernel-checkable, exact-rational Hankel input certificates.
No numerical special-function library contributes a bound or proof assumption.
"""
from fractions import Fraction as F
from pathlib import Path
import math, json
PREC=35
SCALE=10**PREC

def rat(q):
    q=F(q)
    if q.denominator==1:return str(q.numerator) if q>=0 else f'({q.numerator})'
    return f'({q.numerator}/{q.denominator})'

def down(q): q=F(q);return F(q.numerator*SCALE//q.denominator,SCALE)
def up(q):return -down(-F(q))

class Node:
    def __init__(self,g,name,lo,hi):self.g=g;self.name=name;self.lo=F(lo);self.hi=F(hi)
    def __add__(self,y):return self.g.op('add',self,self.g.cast(y))
    def __radd__(self,y):return self.g.cast(y)+self
    def __neg__(self):return self.g.op('neg',self)
    def __sub__(self,y):return self+(-self.g.cast(y))
    def __rsub__(self,y):return self.g.cast(y)+(-self)
    def __mul__(self,y):return self.g.op('mul',self,self.g.cast(y))
    def __rmul__(self,y):return self.g.cast(y)*self
    def __truediv__(self,y):return self*self.g.inv(self.g.cast(y))
    def sq(self):return self*self
    def pow(self,n):
        if n==0:return self.g.cast(1)
        if n==1:return self
        half=self.pow(n//2);value=half*half
        return value*self if n%2 else value
    def exp(self):return self.g.exp(self)

class Generator:
    def __init__(self):self.lines=[];self.nodes=[];self.const={}
    def new(self,expr,lo,hi,proof):
        name=f'z{len(self.nodes)}';lo=down(lo);hi=up(hi);node=Node(self,name,lo,hi);self.nodes.append(node)
        self.lines += [f'  let {name} : ℝ := {expr}',f'  have h{name} : RationalBound {rat(lo)} {rat(hi)} {name} := by',f'    dsimp only [{name}]']
        self.lines += ['    '+x for x in proof]
        return node
    def cast(self,q):
        if isinstance(q,Node):return q
        q=F(q)
        if q not in self.const:self.const[q]=self.new(rat(q),q,q,['constructor <;> norm_num'])
        return self.const[q]
    def op(self,op,x,y=None):
        if op=='add':return self.new(f'{x.name}+{y.name}',x.lo+y.lo,x.hi+y.hi,[f'exact rationalBound_add h{x.name} h{y.name} (by norm_num) (by norm_num)'])
        if op=='neg':return self.new(f'-{x.name}',-x.hi,-x.lo,[f'exact rationalBound_neg h{x.name} (by norm_num) (by norm_num)'])
        if op=='mul':
            vals=[a*b for a in (x.lo,x.hi) for b in (y.lo,y.hi)]
            return self.new(f'{x.name}*{y.name}',min(vals),max(vals),[f'exact rationalBound_mul h{x.name} h{y.name}', '  '+' '.join(['(by norm_num)']*4),'  '+' '.join(['(by norm_num)']*4)])
        raise ValueError(op)
    def alias(self,expr,node,proof):
        return self.new(expr,node.lo,node.hi,proof+[f'exact h{node.name}'])
    def inv(self,x):
        if x.lo>0:return self.new(f'1/{x.name}',1/x.hi,1/x.lo,[f'exact rationalBound_inv_pos h{x.name} (by norm_num) (by norm_num) (by norm_num)'])
        if x.hi<0:return self.new(f'1/{x.name}',1/x.hi,1/x.lo,[f'exact rationalBound_inv_neg h{x.name} (by norm_num) (by norm_num) (by norm_num)'])
        raise ValueError('division interval crosses zero')
    def exp(self,x):
        if max(abs(x.lo),abs(x.hi))>1:
            h=self.new(f'{x.name}/2',x.lo/2,x.hi/2,[f'constructor <;> linarith only [h{x.name}.1,h{x.name}.2]']);e=self.exp(h);v=e*e
            return self.alias(f'Real.exp {x.name}',v,['rw [exp_eq_half_square]'])
        def poly(q):return sum(q**k/F(math.factorial(k)) for k in range(18))
        def err(q):return abs(q)**18*F(19,math.factorial(18)*18)
        return self.new(f'Real.exp {x.name}',poly(x.lo)-err(x.lo),poly(x.hi)+err(x.hi),[f'exact rationalBound_exp h{x.name} (by norm_num) (by norm_num)','  (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])','  (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])'])
    def error(self,expr,node,e,proof):
        return self.new(expr,node.lo-e,node.hi+e,[f'exact rationalBound_of_error (e := {rat(e)}) h{node.name} ({proof}) (by norm_num) (by norm_num)'])
    def finish(self,path,prefix,tail):Path(path).write_text(prefix+'\n'.join(self.lines)+'\n'+tail)

NU_LO=F(math.isqrt(221*10**80),10**41)
NU_HI=NU_LO+F(1,10**41)
PI_LO=F(314159265358979323846,10**20)
PI_HI=F(314159265358979323847,10**20)

COMMON_HEADER='import Mukanov.QSI.HankelCertificateArithmetic\nimport Mukanov.QSI.HankelInput\n\nnamespace Mukanov\n\n'

def fundamental_constants(root):
    g=Generator()
    nu=g.new('qsiHankelOrder (1/5)',NU_LO,NU_HI,[
        'rw [qsiHankelOrder_benchmark]',
        'have h := Real.sq_sqrt (show (0:ℝ) ≤ 221 by norm_num)',
        'have hp := Real.sqrt_nonneg (221:ℝ)',
        'constructor <;> nlinarith only [h,hp]'])
    pi=g.new('Real.pi',PI_LO,PI_HI,['constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]'])
    def logratio(x,n):
        v=2*sum(x**(2*k+1)/F(2*k+1) for k in range(n));err=2*x**(2*n+1)/(1-x*x)
        return g.new(f'Real.log ((1+{rat(x)})/(1-{rat(x)}))',v,v+err,[f'exact rationalBound_log_ratio (by norm_num) (by norm_num) {n}', '  (by norm_num [logRatioPolynomial,Finset.sum_range_succ])','  (by norm_num [logRatioPolynomial,Finset.sum_range_succ])'])
    l2r=logratio(F(1,3),25)
    l2=g.alias('Real.log 2',l2r,['convert h'+l2r.name+' using 1 <;> norm_num ['+l2r.name+']'])
    # alias above requires a direct proof rather than an extra exact.
    g.lines=g.lines[:-1]
    l5r=logratio(F(1,9),14)
    l5=g.alias('Real.log (5/4)',l5r,['convert h'+l5r.name+' using 1 <;> norm_num ['+l5r.name+']']);g.lines=g.lines[:-1]
    v32=5*l2;v20=4*l2+l5
    l32=g.alias('Real.log 32',v32,['rw [log_thirtytwo]'])
    l20=g.alias('Real.log 20',v20,['rw [log_twenty]'])
    vals={'nu':nu,'pi':pi,'log32':l32,'log20':l20}
    types=[f'RationalBound {rat(v.lo)} {rat(v.hi)} {expr}' for v,expr in [(nu,'(qsiHankelOrder (1/5))'),(pi,'Real.pi'),(l32,'(Real.log 32)'),(l20,'(Real.log 20)')]]
    prefix=COMMON_HEADER+'set_option maxHeartbeats 1200000 in\ntheorem qsiHankelBenchmark_constants :\n    '+' ∧\n    '.join(types)+' := by\n'
    tail='  exact ⟨'+','.join('h'+v.name for v in vals.values())+'⟩\n\nend Mukanov\n'
    g.finish(root/'Mukanov/QSI/HankelBenchmarkConstants.lean',prefix,tail)
    return {k:(v.lo,v.hi) for k,v in vals.items()}

def gamma_certificates(root,bounds):
    files=[]; results={}; rat_=rat
    for kind,expr,ab in [('Nu','qsiHankelOrder (1/5)',bounds['nu']),('TwoMinusNu','2-qsiHankelOrder (1/5)',(2-bounds['nu'][1],2-bounds['nu'][0]))]:
        lo,hi=ab;previous=(F(0),F(0));theorems=[]
        for start in range(0,128,32):
            end=start+32;lines=[f'  let a : ℝ := {expr}',f'  have ha : RationalBound {rat(lo)} {rat(hi)} a := by',
              '    have h := qsiHankelBenchmark_constants.1']
            if kind=='Nu':lines+=['    exact h']
            else:lines+=['    constructor <;> linarith only [h.1,h.2]']
            if start==0:lines+=[f'  have hs{start} : RationalBound 0 0 (gammaPartial a 0) := by simp [RationalBound]']
            else:lines+=[f'  have hs{start} := qsiGammaPartial{kind}{start}']
            for k in range(start,end):
                c=F((-32)**k,math.factorial(k));vals=[c/(lo+k),c/(hi+k)];tl,tu=down(min(vals)),up(max(vals))
                lines += [f'  have ht{k} : RationalBound {rat(tl)} {rat(tu)} ((-(32:ℝ))^{k}/(Nat.factorial {k} : ℝ)/(a+{k})) := by',
                 f'    have h := rationalBound_div_shift_{"pos" if c>=0 else "neg"} ha (k := {k}) (c := {rat(c)}) (l := {rat(tl)}) (u := {rat(tu)})',
                 '      (by norm_num) (by norm_num) (by norm_num) (by norm_num)',
                 f'    convert h using 1 <;> norm_num [Nat.factorial,a]']
                pl,pu=down(previous[0]+tl),up(previous[1]+tu)
                lines += [f'  have hs{k+1} : RationalBound {rat(pl)} {rat(pu)} (gammaPartial a {k+1}) := by',
                 f'    have h := rationalBound_add (l := {rat(pl)}) (u := {rat(pu)}) hs{k} ht{k} (by norm_num) (by norm_num)',
                 f'    rw [show ({k+1}:ℕ)={k}+1 by norm_num,gammaPartial_succ]',
                 '    convert h using 1 <;> norm_num [Nat.factorial,a]']
                previous=(pl,pu)
            st=f'set_option maxHeartbeats 1800000 in\ntheorem qsiGammaPartial{kind}{end} : RationalBound {rat(previous[0])} {rat(previous[1])}\n    (gammaPartial ({expr}) {end}) := by\n'
            theorems.append(st+'\n'.join(lines)+f'\n  exact hs{end}\n')
        g=Generator();a=g.new(expr,lo,hi,['have h := qsiHankelBenchmark_constants.1', 'exact h' if kind=='Nu' else 'constructor <;> linarith only [h.1,h.2]'])
        logT=g.new('Real.log 32',*bounds['log32'],['exact qsiHankelBenchmark_constants.2.2.1'])
        expv=(a*logT).exp()
        power=g.alias(f'(32:ℝ)^{a.name}',expv,['rw [positive_rpow_exp 32 _ (by norm_num)]'])
        poly=g.new(f'gammaPartial {a.name} 128',*previous,[f'exact qsiGammaPartial{kind}128'])
        approxval=power*poly
        actualapprox=g.alias(f'gammaFiniteApprox 32 128 {a.name}',approxval,['rw [gammaFiniteApprox_partial]'])
        final=g.error(f'Real.Gamma {a.name}',actualapprox,F(1,10**11),f'by apply gamma_benchmark_truncation <;> linarith only [h{a.name}.1,h{a.name}.2]')
        title=f'set_option maxHeartbeats 1800000 in\ntheorem qsiGamma{kind}_bound : RationalBound {rat(final.lo)} {rat(final.hi)}\n    (Real.Gamma ({expr})) := by\n'
        content='import Mukanov.QSI.HankelBenchmarkConstants\n\nnamespace Mukanov\n\n'+'\n'.join(theorems)+ '\n'+title+'\n'.join(g.lines)+f'\n  exact h{final.name}\n\nend Mukanov\n'
        path=root/f'Mukanov/QSI/HankelGamma{kind}.lean';path.write_text(content);files.append(path);results[kind]=(final.lo,final.hi)
    return results

def algebra_alias(g,expr,node,proof):
    names=','.join(n.name for n in g.nodes)
    return g.new(expr,node.lo,node.hi,proof+[f'convert h{node.name} using 1 <;> (try dsimp only [{names}]) <;> ring_nf'])

def bessel_certificates(root,bounds,gammas):
    results={}
    for kind in ['Nu','NuMinusOne','NegNu','OneMinusNu']:
        g=Generator()
        nu=g.new('qsiHankelOrder (1/5)',*bounds['nu'],['exact qsiHankelBenchmark_constants.1'])
        gn=g.new(f'Real.Gamma {nu.name}',*gammas['Nu'],['exact qsiGammaNu_bound'])
        gm=g.new(f'Real.Gamma (2-{nu.name})',*gammas['TwoMinusNu'],['exact qsiGammaTwoMinusNu_bound'])
        log20=g.new('Real.log 20',*bounds['log20'],['exact qsiHankelBenchmark_constants.2.2.2'])
        invgn=g.inv(gn);invgm=g.inv(gm)
        if kind=='Nu':order=nu;a=nu+1;initial=g.inv(nu*gn);extra=[f'rw [Real.Gamma_add_one (show {nu.name} ≠ 0 by linarith only [h{nu.name}.1])]']
        elif kind=='NuMinusOne':order=nu-1;a=nu;initial=invgn;extra=[]
        elif kind=='NegNu':order=-nu;a=1-nu;initial=a*invgm;extra=[f'rw [real_Gamma_reciprocal_recurrence {a.name}]']
        else:order=1-nu;a=2-nu;initial=invgm;extra=[]
        x=g.cast(F(-1,400))
        term=algebra_alias(g,f'real0F1Term {a.name} {x.name} 0',initial,['rw [real0F1Term_zero]']+extra)
        partial=g.new(f'besselPartial {a.name} {x.name} 0',0,0,['simp [RationalBound]'])
        for k in range(8):
            newpartial=partial+term
            partial=algebra_alias(g,f'besselPartial {a.name} {x.name} {k+1}',newpartial,[f'rw [show ({k+1}:ℕ)={k}+1 by norm_num,besselPartial_succ]'])
            nplus=g.cast(k+1);ashift=a+k;den=nplus*ashift;v=(term*x)/den
            pn=f'by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [h{a.name}.1,h{a.name}.2]'
            term=algebra_alias(g,f'real0F1Term {a.name} {x.name} {k+1}',v,[f'rw [show ({k+1}:ℕ)={k}+1 by norm_num,real0F1Term_succ {a.name} {x.name} {k} ({pn})]'])
        e=2*max(abs(term.lo),abs(term.hi))
        tailproof=f"""by
      have h := real0F1_truncation (a := {a.name}) (x := {x.name})
        (by linarith only [h{a.name}.1]) (by norm_num [{x.name}]) (N := 8) (by norm_num)
      have ht : |{term.name}| ≤ {rat(e/2)} := by
        apply abs_le.mpr
        constructor <;> linarith only [h{term.name}.1,h{term.name}.2]
      change |real0F1 {a.name} {x.name}-{partial.name}| ≤ 2*|{term.name}| at h
      exact h.trans (by linarith only [ht])"""
        series=g.error(f'real0F1 {a.name} {x.name}',partial,e,tailproof)
        xp=((-order)*log20).exp()
        power=algebra_alias(g,f'(1/20 : ℝ)^{order.name}',xp,['rw [one_twentieth_rpow]'])
        value=power*series
        J=algebra_alias(g,f'qsiBesselJ {order.name} (1/10)',value,['unfold qsiBesselJ','norm_num only'])
        expr={'Nu':'qsiHankelOrder (1/5)','NuMinusOne':'qsiHankelOrder (1/5)-1','NegNu':'-(qsiHankelOrder (1/5))','OneMinusNu':'1-qsiHankelOrder (1/5)'}[kind]
        prefix='import Mukanov.QSI.HankelGammaNu\nimport Mukanov.QSI.HankelGammaTwoMinusNu\n\nnamespace Mukanov\n\nset_option maxHeartbeats 2400000 in\ntheorem qsiBessel'+kind+'_bound : RationalBound '+rat(J.lo)+' '+rat(J.hi)+'\n    (qsiBesselJ ('+expr+') (1/10)) := by\n'
        g.finish(root/f'Mukanov/QSI/HankelBessel{kind}.lean',prefix,f'  exact h{J.name}\n\nend Mukanov\n')
        results[kind]=(J.lo,J.hi)
    return results

def hankel_input_certificate(root,bounds,jbounds):
    g=Generator()
    nu=g.new('qsiHankelOrder (1/5)',*bounds['nu'],['exact qsiHankelBenchmark_constants.1'])
    pi=g.new('Real.pi',*bounds['pi'],['exact qsiHankelBenchmark_constants.2.1'])
    js={}
    orders={'Nu':nu,'NuMinusOne':nu-1,'NegNu':-nu,'OneMinusNu':1-nu}
    for kind in ['Nu','NuMinusOne','NegNu','OneMinusNu']:
        js[kind]=g.new(f'qsiBesselJ {orders[kind].name} (1/10)',*jbounds[kind],[f'exact qsiBessel{kind}_bound'])
    rawangle=pi*(nu-F(3,2))
    angle=algebra_alias(g,f'Real.pi*({nu.name}-3/2)',rawangle,[])
    cp=1-angle.pow(2)/2+angle.pow(4)/24-angle.pow(6)/720
    sp=angle-angle.pow(3)/6+angle.pow(5)/120-angle.pow(7)/5040
    cp=algebra_alias(g,f'trigCos7 {angle.name}',cp,['unfold trigCos7'])
    sp=algebra_alias(g,f'trigSin7 {angle.name}',sp,['unfold trigSin7'])
    r=max(abs(angle.lo),abs(angle.hi));e=2*r**8/F(math.factorial(8))
    proof=(f'by have h := trigTaylor7_error_of_le (x := {angle.name}) (r := {rat(r)}) '
        f'(by apply abs_le.mpr; constructor <;> linarith only [h{angle.name}.1,h{angle.name}.2]) (by norm_num); '
        f'convert h.PART using 1 <;> norm_num [Nat.factorial]')
    ca=g.error(f'Real.cos {angle.name}',cp,e,proof.replace('PART','1'))
    sa=g.error(f'Real.sin {angle.name}',sp,e,proof.replace('PART','2'))
    cs=algebra_alias(g,f'Real.cos (Real.pi*{nu.name})',sa,['rw [cos_order_shift]'])
    sn=algebra_alias(g,f'Real.sin (Real.pi*{nu.name})',-ca,['rw [sin_order_shift]'])
    y=(cs*js['Nu']-js['NegNu'])/sn
    Y=algebra_alias(g,f'qsiBesselYNoninteger {nu.name} (1/10)',y,['unfold qsiBesselYNoninteger'])
    ym=(cs*js['NuMinusOne']+js['OneMinusNu'])/sn
    Ym=algebra_alias(g,f'qsiBesselYNoninteger ({nu.name}-1) (1/10)',ym,[
        'unfold qsiBesselYNoninteger',
        f'rw [mul_sub,mul_one,Real.sin_sub_pi,Real.cos_sub_pi,show -({nu.name}-1)=1-{nu.name} by ring]',
        'simp only [div_neg,neg_sub,neg_add_rev]'])
    s=pi/F(4)*(js['Nu'].sq()+Y.sq())
    q=-pi/F(4)*(F(1,10)*(js['Nu']*js['NuMinusOne']+Y*Ym)+(F(3,2)-nu)*(js['Nu'].sq()+Y.sq()))
    S=algebra_alias(g,f'qsiHankelS {nu.name} (1/10)',s,['unfold qsiHankelS'])
    Q=algebra_alias(g,f'qsiHankelQ {nu.name} (1/10)',q,['unfold qsiHankelQ'])
    assert F(46579622,100000)<=S.lo<=S.hi<=F(46579623,100000), (float(S.lo),float(S.hi))
    assert -F(10956191,1000000)<=Q.lo<=Q.hi<=-F(10956190,1000000), (float(Q.lo),float(Q.hi))
    prefix=''.join('import Mukanov.QSI.HankelBessel'+x+'\n' for x in js)
    prefix+='\nnamespace Mukanov\n\nset_option maxHeartbeats 1800000 in\n/-- Exact canonical Hankel input at the manuscript benchmark. These are\nproved interval memberships, not assumptions on arbitrary shell amplitudes. -/\ntheorem qsiHankel_actual_benchmark_intervals :\n    RationalBound (46579622/100000) (46579623/100000) (qsiHankelS (qsiHankelOrder (1/5)) (1/10)) ∧\n    RationalBound (-10956191/1000000) (-10956190/1000000) (qsiHankelQ (qsiHankelOrder (1/5)) (1/10)) ∧\n    Real.sin (Real.pi*qsiHankelOrder (1/5)) ≠ 0 := by\n'
    tail=f'  refine ⟨rationalBound_widen h{S.name} (by norm_num) (by norm_num),\n    rationalBound_widen h{Q.name} (by norm_num) (by norm_num),?_⟩\n  have hneg : {sn.name} < 0 := by linarith only [h{sn.name}.2]\n  exact ne_of_lt hneg\n\nend Mukanov\n'
    g.finish(root/'Mukanov/QSI/HankelBenchmark.lean',prefix,tail)
    return {'s':(S.lo,S.hi),'q':(Q.lo,Q.hi),'sin':(sn.lo,sn.hi)}

GENERATED_MODULES = (
    'HankelBenchmarkConstants', 'HankelGammaNu', 'HankelGammaTwoMinusNu',
    'HankelBesselNu', 'HankelBesselNuMinusOne', 'HankelBesselNegNu',
    'HankelBesselOneMinusNu', 'HankelBenchmark',
)

def generate_all(root: Path) -> dict:
    """Generate all proof sources; mathematical validity is checked by Lean."""
    root = Path(root)
    (root / 'Mukanov/QSI').mkdir(parents=True, exist_ok=True)
    constants = fundamental_constants(root)
    gammas = gamma_certificates(root, constants)
    bessel = bessel_certificates(root, constants, gammas)
    moments = hankel_input_certificate(root, constants, bessel)
    return {'precision_decimal_digits': PREC, 'gamma_cutoff': 32,
            'gamma_polynomial_terms': 128, 'gamma_error_bound': '1/100000000000',
            'bessel_polynomial_terms': 8, 'bessel_tail_ratio': '1/2',
            'hankel_mu': '1/5', 'hankel_sigma_c': '1/10',
            'bounds': {k: [str(v[0]), str(v[1])] for k, v in moments.items()},
            'modules': list(GENERATED_MODULES)}

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--summary', type=Path)
    args = parser.parse_args()
    summary = generate_all(args.root)
    encoded = json.dumps(summary, indent=2) + '\n'
    if args.summary:
        args.summary.parent.mkdir(parents=True, exist_ok=True)
        args.summary.write_text(encoded)
    print(encoded, end='')
