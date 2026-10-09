from fractions import Fraction as F
from pathlib import Path
import math, json, sys
SCALE=10**14

def rat(x):
    x=F(x)
    return (str(x.numerator) if x.numerator>=0 else f'({x.numerator})') if x.denominator==1 else f'({x.numerator}/{x.denominator})'
def rndlo(x): return F(x.numerator*SCALE//x.denominator,SCALE)
def rndhi(x): return -rndlo(-x)

class Node:
    def __init__(self,g,name,lo,hi): self.g=g; self.name=name; self.lo=F(lo); self.hi=F(hi)
    def __add__(self,y):return self.g.op('add',self,self.g.cast(y))
    def __radd__(self,y):return self.g.cast(y)+self
    def __neg__(self):return self.g.op('neg',self)
    def __sub__(self,y):return self+(-self.g.cast(y))
    def __rsub__(self,y):return self.g.cast(y)+(-self)
    def __mul__(self,y):return self.g.op('mul',self,self.g.cast(y))
    def __rmul__(self,y):return self.g.cast(y)*self
    def __truediv__(self,y):return self*self.g.op('inv',self.g.cast(y))
    def sq(self):return self*self
    def exp(self):return self.g.op('exp',self)

class Generator:
    def __init__(self): self.lines=[];self.nodes=[];self.const={}
    def new(self,expr,lo,hi,proof):
        name='z'+str(len(self.nodes));lo=rndlo(F(lo));hi=rndhi(F(hi));n=Node(self,name,lo,hi);self.nodes.append(n)
        self.lines += [f'  let {name} : ℝ := {expr}',f'  have h{name} : RationalBound {rat(lo)} {rat(hi)} {name} := by',f'    dsimp only [{name}]']
        self.lines += ['    '+line for line in proof]
        return n
    def cast(self,x):
        if isinstance(x,Node):return x
        x=F(x)
        if x not in self.const:self.const[x]=self.new(rat(x),x,x,['constructor <;> norm_num'])
        return self.const[x]
    def alias(self,expr,n,proof):
        names=','.join(x.name for x in self.nodes)
        return self.new(expr,n.lo,n.hi,proof+[f'convert h{n.name} using 1 <;> dsimp only [{names}] <;> ring_nf'])
    def op(self,op,x,y=None):
        if op=='add':return self.new(f'{x.name}+{y.name}',x.lo+y.lo,x.hi+y.hi,[f'exact rationalBound_add h{x.name} h{y.name} (by norm_num) (by norm_num)'])
        if op=='neg':return self.new(f'-{x.name}',-x.hi,-x.lo,[f'exact rationalBound_neg h{x.name} (by norm_num) (by norm_num)'])
        if op=='mul':
            p=[a*b for a in (x.lo,x.hi) for b in (y.lo,y.hi)]
            return self.new(f'{x.name}*{y.name}',min(p),max(p),[f'exact rationalBound_mul h{x.name} h{y.name}', '  '+ ' '.join(['(by norm_num)']*4),'  '+ ' '.join(['(by norm_num)']*4)])
        if op=='inv':
            assert x.lo>0,(x.name,float(x.lo),float(x.hi))
            return self.new(f'1/{x.name}',1/x.hi,1/x.lo,[f'exact rationalBound_inv_pos h{x.name} (by norm_num) (by norm_num) (by norm_num)'])
        if op=='exp':
            if max(abs(x.lo),abs(x.hi))>1:
                half=x/F(2);e=half.exp();sq=e*e
                return self.alias(f'Real.exp {x.name}',sq,['rw [exp_eq_half_square]'])
            def poly(z):return sum(z**k/F(math.factorial(k)) for k in range(18))
            def err(z):return abs(z)**18*F(19,math.factorial(18)*18)
            return self.new(f'Real.exp {x.name}',poly(x.lo)-err(x.lo),poly(x.hi)+err(x.hi),[f'exact rationalBound_exp h{x.name} (by norm_num) (by norm_num)', '  (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])', '  (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])'])
        raise ValueError(op)

def generate(out):
    g=Generator()
    s=g.new('s',F(46579622,100000),F(46579623,100000),['convert hs using 1 <;> norm_num'])
    q=g.new('q',-F(10956191,1000000),-F(10956190,1000000),['convert hq using 1 <;> norm_num'])
    mu=g.cast(F(1,5)); two=g.cast(2);three=g.cast(3)
    gap=g.new('qsiGap (1/5)',F(2973213749463,10**12),F(2973213749464,10**12),[
        'have h := Real.sq_sqrt (show (0:ℝ) ≤ 9-4*(1/5:ℝ)^2 by norm_num)',
        'have hn := Real.sqrt_nonneg (9-4*(1/5:ℝ)^2)',
        'unfold qsiGap', 'constructor <;> nlinarith'])
    lsraw=(-three+gap)/2
    ls=g.alias('qsiLambdaSlow (1/5)',lsraw,['change RationalBound _ _ ((-3+qsiGap (1/5))/2)'])
    lfraw=(-three-gap)/2
    lf=g.alias('qsiLambdaFast (1/5)',lfraw,['change RationalBound _ _ ((-3-qsiGap (1/5))/2)'])
    a=3*s;b=3*q;c=3*(q.sq()+F(1,4))/s
    Vraw=mu*((c+(mu.sq()+9)*a+6*b)/(6*mu.sq()))
    V=g.alias('qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)',Vraw,['change RationalBound _ _ ((1/5)*((3*(q^2+1/4)/s+((1/5)^2+9)*(3*s)+6*(3*q))/(6*(1/5)^2)))','simp only [pow_two]'])
    fnraw=(ls.sq()+mu.sq())/gap.sq()
    fn=g.alias('‖qsiFastVector (1/5)‖^2',fnraw,['rw [qsiFastVector_norm_sq_rational]','simp only [pow_two]'])
    ffraw=(ls.sq()*a-2*ls*b+c)/gap.sq()
    ff=g.alias('qsiEigenDiffusion (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) 1 1',ffraw,['rw [qsiEigenDiffusion_fast_entry]','simp only [pow_two]'])
    A=(3*fn)/V
    B=(mu*ff)/((-2*lf)*V)
    e1=(2*lf*F(1,10)).exp();e3=(2*lf*F(3,10)).exp()
    U=B+(A-B)*e1
    L=(20*fn*e3)/V
    R=c+mu.sq()*a+3*b
    Rcoef=R.sq()/gap.sq()
    def H(alpha,t):return (1-(alpha*t).exp())/(-alpha)
    def witness(t):
        hs=H(2*ls,t);hf=H(2*lf,t);h3=H(g.cast(-3),t)
        det=F(9,4)*hs*hf+Rcoef*(hs*hf-h3.sq())
        return (1+(g.cast(-3)*t).exp()).sq()-4*det
    W1=witness(F(1,10));W3=witness(F(3,10))
    outs={'V':V,'A':A,'B':B,'U':U,'L':L,'W1':W1,'W3':W3}
    print(json.dumps({k:[float(n.lo),float(n.hi)] for k,n in outs.items()},indent=2))
    assert B.hi<=A.lo and U.hi<=F(3,4*10**6) and W1.lo>=F(29,10) and W3.hi<=-F(2,5) and L.lo>=F(7,5*10**6)
    statement='''import Mukanov.QSI.RationalCertificates

namespace Mukanov
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2400000 in
/-- Rational box certificate on the normalized shell chart. This does NOT
assert that actual Hankel amplitudes lie in the displayed box. -/
theorem qsiBoundaryBenchmark_enclosures (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    let a := 3*s
    let b := 3*q
    let c := 3*(q^2+1/4)/s
    let V := qsiStationaryFieldVariance (1/5) a b c
    0 < V ∧
    (1/5)*qsiEigenDiffusion (1/5) a b c 1 1/(-2*qsiLambdaFast (1/5)*V) ≤
      3*‖qsiFastVector (1/5)‖^2/V ∧
    qsiActualSlowUpperSq (1/5) 1 a b c V (1/10) ≤ (3/4)*(1/1000000) ∧
    (29/10 : ℝ) ≤ qsiEBWitness (1/5) a b c (1/10) ∧
    qsiEBWitness (1/5) a b c (3/10) ≤ -(2/5) ∧
    (7/5)*(1/1000000) ≤ 20*‖qsiFastVector (1/5)‖^2*Real.exp (2*qsiLambdaFast (1/5)*(3/10))/V := by
  have hmu : (0:ℝ) < 1/5 := by norm_num
  have hlight : (1/5:ℝ) < 3/2 := by norm_num
  have hspos : 0 < s := by linarith only [hs.1]
'''
    tail=f'''  have hVpos : 0 < {V.name} := by linarith only [h{V.name}.1]
  have hU : qsiActualSlowUpperSq (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
      (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) (1/10) = {U.name} := by
    rw [qsiActualSlowUpperSq_eq hmu hlight hVpos.ne']
    norm_num only [show (2*(1:ℝ)+1)=3 by norm_num]
    rfl
  have hW1 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (1/10) = {W1.name} := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(1/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)-qsiH (-3) (1/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    rfl
  have hW3 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (3/10) = {W3.name} := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(3/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)-qsiH (-3) (3/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    rfl
  refine ⟨hVpos, ?_, ?_, ?_, ?_, ?_⟩
  · change {B.name} ≤ {A.name}
    linarith only [h{B.name}.2,h{A.name}.1]
  · rw [hU]
    linarith only [h{U.name}.2]
  · rw [hW1]
    linarith only [h{W1.name}.1]
  · rw [hW3]
    linarith only [h{W3.name}.2]
  · change (7/5)*(1/1000000) ≤ {L.name}
    linarith only [h{L.name}.1]

end Mukanov
'''
    names=','.join(x.name for x in g.nodes)
    tail=tail.replace('    rfl',f'    dsimp only [slowUpperSq,{names}]\n    ring_nf')
    tail=tail.replace(f'  · change {B.name} ≤ {A.name}\n    linarith only [h{B.name}.2,h{A.name}.1]',f'  · have hbound : {B.name} ≤ {A.name} := by linarith only [h{B.name}.2,h{A.name}.1]\n    convert hbound using 1 <;> dsimp only [{names}] <;> ring_nf')
    tail=tail.replace(f'  · change (7/5)*(1/1000000) ≤ {L.name}\n    linarith only [h{L.name}.1]',f'  · have hbound : (7/5)*(1/1000000) ≤ {L.name} := by linarith only [h{L.name}.1]\n    convert hbound using 1 <;> dsimp only [{names}] <;> ring_nf')
    Path(out).write_text(statement+'\n'.join(g.lines)+'\n'+tail)
    return outs

if __name__=='__main__':generate(sys.argv[1] if len(sys.argv)>1 else 'BoundaryBenchmark.lean')
