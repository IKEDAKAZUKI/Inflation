import Mukanov.QSI.RationalCertificates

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
  let z0 : ℝ := s
  have hz0 : RationalBound (23289811/50000) (46579623/100000) z0 := by
    dsimp only [z0]
    convert hs using 1 <;> norm_num
  let z1 : ℝ := q
  have hz1 : RationalBound (-10956191/1000000) (-1095619/100000) z1 := by
    dsimp only [z1]
    convert hq using 1 <;> norm_num
  let z2 : ℝ := (1/5)
  have hz2 : RationalBound (1/5) (1/5) z2 := by
    dsimp only [z2]
    constructor <;> norm_num
  let z3 : ℝ := 2
  have hz3 : RationalBound 2 2 z3 := by
    dsimp only [z3]
    constructor <;> norm_num
  let z4 : ℝ := 3
  have hz4 : RationalBound 3 3 z4 := by
    dsimp only [z4]
    constructor <;> norm_num
  let z5 : ℝ := qsiGap (1/5)
  have hz5 : RationalBound (2973213749463/1000000000000) (371651718683/125000000000) z5 := by
    dsimp only [z5]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 9-4*(1/5:ℝ)^2 by norm_num)
    have hn := Real.sqrt_nonneg (9-4*(1/5:ℝ)^2)
    unfold qsiGap
    constructor <;> nlinarith
  let z6 : ℝ := -z4
  have hz6 : RationalBound (-3) (-3) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z7 : ℝ := z6+z5
  have hz7 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz6 hz5 (by norm_num) (by norm_num)
  let z8 : ℝ := 1/z3
  have hz8 : RationalBound (1/2) (1/2) z8 := by
    dsimp only [z8]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z9 : ℝ := z7*z8
  have hz9 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz7 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := qsiLambdaSlow (1/5)
  have hz10 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z10 := by
    dsimp only [z10]
    change RationalBound _ _ ((-3+qsiGap (1/5))/2)
    convert hz9 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9] <;> ring_nf
  let z11 : ℝ := -z4
  have hz11 : RationalBound (-3) (-3) z11 := by
    dsimp only [z11]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z12 : ℝ := -z5
  have hz12 : RationalBound (-371651718683/125000000000) (-2973213749463/1000000000000) z12 := by
    dsimp only [z12]
    exact rationalBound_neg hz5 (by norm_num) (by norm_num)
  let z13 : ℝ := z11+z12
  have hz13 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z13 := by
    dsimp only [z13]
    exact rationalBound_add hz11 hz12 (by norm_num) (by norm_num)
  let z14 : ℝ := 1/z3
  have hz14 : RationalBound (1/2) (1/2) z14 := by
    dsimp only [z14]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z15 : ℝ := z13*z14
  have hz15 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz13 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := qsiLambdaFast (1/5)
  have hz16 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z16 := by
    dsimp only [z16]
    change RationalBound _ _ ((-3-qsiGap (1/5))/2)
    convert hz15 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15] <;> ring_nf
  let z17 : ℝ := z4*z0
  have hz17 : RationalBound (69869433/50000) (139738869/100000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz4 hz0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := z4*z1
  have hz18 : RationalBound (-32868573/1000000) (-3286857/100000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz4 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z1*z1
  have hz19 : RationalBound (1200380993161/10000000000) (120038121228481/1000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz1 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := (1/4)
  have hz20 : RationalBound (1/4) (1/4) z20 := by
    dsimp only [z20]
    constructor <;> norm_num
  let z21 : ℝ := z19+z20
  have hz21 : RationalBound (1202880993161/10000000000) (120288121228481/1000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_add hz19 hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := z4*z21
  have hz22 : RationalBound (3608642979483/10000000000) (360864363685443/1000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_mul hz4 hz21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z23 : ℝ := 1/z0
  have hz23 : RationalBound (42937230299/20000000000000) (42937231221/20000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_inv_pos hz0 (by norm_num) (by norm_num) (by norm_num)
  let z24 : ℝ := z22*z23
  have hz24 : RationalBound (15494513467693/20000000000000) (15494516622981/20000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_mul hz22 hz23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z25 : ℝ := z2*z2
  have hz25 : RationalBound (1/25) (1/25) z25 := by
    dsimp only [z25]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z26 : ℝ := 9
  have hz26 : RationalBound 9 9 z26 := by
    dsimp only [z26]
    constructor <;> norm_num
  let z27 : ℝ := z25+z26
  have hz27 : RationalBound (226/25) (226/25) z27 := by
    dsimp only [z27]
    exact rationalBound_add hz25 hz26 (by norm_num) (by norm_num)
  let z28 : ℝ := z27*z17
  have hz28 : RationalBound (7895245929/625000) (15790492197/1250000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz27 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := z24+z28
  have hz29 : RationalBound (252663364241467693/20000000000000) (252663369668622981/20000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_add hz24 hz28 (by norm_num) (by norm_num)
  let z30 : ℝ := 6
  have hz30 : RationalBound 6 6 z30 := by
    dsimp only [z30]
    constructor <;> norm_num
  let z31 : ℝ := z30*z18
  have hz31 : RationalBound (-98605719/500000) (-9860571/50000) z31 := by
    dsimp only [z31]
    exact rationalBound_mul hz30 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z32 : ℝ := z29+z31
  have hz32 : RationalBound (248719135481467693/20000000000000) (248719141268622981/20000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz29 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := z2*z2
  have hz33 : RationalBound (1/25) (1/25) z33 := by
    dsimp only [z33]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z34 : ℝ := z30*z33
  have hz34 : RationalBound (6/25) (6/25) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz30 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := 1/z34
  have hz35 : RationalBound (208333333333333/50000000000000) (416666666666667/100000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_inv_pos hz34 (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := z32*z35
  have hz36 : RationalBound (259082432793195099/5000000000000) (5181648776429649583/100000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz32 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z2*z36
  have hz37 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz2 hz36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)
  have hz38 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z38 := by
    dsimp only [z38]
    change RationalBound _ _ ((1/5)*((3*(q^2+1/4)/s+((1/5)^2+9)*(3*s)+6*(3*q))/(6*(1/5)^2)))
    simp only [pow_two]
    convert hz37 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37] <;> ring_nf
  let z39 : ℝ := z10*z10
  have hz39 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := z2*z2
  have hz40 : RationalBound (1/25) (1/25) z40 := by
    dsimp only [z40]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z41 : ℝ := z39+z40
  have hz41 : RationalBound (1004484395111/25000000000000) (2008968790223/50000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz39 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := z5*z5
  have hz42 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z43 : ℝ := 1/z42
  have hz43 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_inv_pos hz42 (by norm_num) (by norm_num) (by norm_num)
  let z44 : ℝ := z41*z43
  have hz44 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz41 hz43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := ‖qsiFastVector (1/5)‖^2
  have hz45 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z45 := by
    dsimp only [z45]
    rw [qsiFastVector_norm_sq_rational]
    simp only [pow_two]
    convert hz44 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44] <;> ring_nf
  let z46 : ℝ := z10*z10
  have hz46 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := z46*z17
  have hz47 : RationalBound (25065771500283/100000000000000) (12532886020603/50000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_mul hz46 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z3*z10
  have hz48 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := z48*z18
  have hz49 : RationalBound (17608515015601/20000000000000) (5502661444823/6250000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_mul hz48 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z50 : ℝ := -z49
  have hz50 : RationalBound (-5502661444823/6250000000000) (-17608515015601/20000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_neg hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := z47+z50
  have hz51 : RationalBound (-12595362323377/20000000000000) (-62976803036799/100000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_add hz47 hz50 (by norm_num) (by norm_num)
  let z52 : ℝ := z51+z24
  have hz52 : RationalBound (724787786079/5000000000000) (7247890039053/50000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_add hz51 hz24 (by norm_num) (by norm_num)
  let z53 : ℝ := z5*z5
  have hz53 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := 1/z53
  have hz54 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_inv_pos hz53 (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z52*z54
  have hz55 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz52 hz54
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := qsiEigenDiffusion (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) 1 1
  have hz56 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z56 := by
    dsimp only [z56]
    rw [qsiEigenDiffusion_fast_entry]
    simp only [pow_two]
    convert hz55 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55] <;> ring_nf
  let z57 : ℝ := z4*z45
  have hz57 : RationalBound (1363553477523/100000000000000) (1363553477529/100000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz4 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := 1/z38
  have hz58 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z59 : ℝ := z57*z58
  have hz59 : RationalBound (131575251/100000000000000) (26315051/20000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_mul hz57 hz58
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z60 : ℝ := z2*z56
  have hz60 : RationalBound (327958274243/100000000000000) (327958825297/100000000000000) z60 := by
    dsimp only [z60]
    exact rationalBound_mul hz2 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z61 : ℝ := (-2)
  have hz61 : RationalBound (-2) (-2) z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z61*z16
  have hz62 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz61 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := z62*z38
  have hz63 : RationalBound (6190218999218546421/100000000000000) (6190219143252579013/100000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz62 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := 1/z63
  have hz64 : RationalBound (1615451693/100000000000000) (403862933/25000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := z60*z64
  have hz65 : RationalBound (5298007/100000000000000) (5298017/100000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_mul hz60 hz64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z3*z16
  have hz66 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := (1/10)
  have hz67 : RationalBound (1/10) (1/10) z67 := by
    dsimp only [z67]
    constructor <;> norm_num
  let z68 : ℝ := z66*z67
  have hz68 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_mul hz66 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z69 : ℝ := Real.exp z68
  have hz69 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_exp hz68 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z70 : ℝ := z3*z16
  have hz70 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := (3/10)
  have hz71 : RationalBound (3/10) (3/10) z71 := by
    dsimp only [z71]
    constructor <;> norm_num
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := 1/z3
  have hz73 : RationalBound (1/2) (1/2) z73 := by
    dsimp only [z73]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z72*z73
  have hz74 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_mul hz72 hz73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := Real.exp z74
  have hz75 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_exp hz74 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z76 : ℝ := z75*z75
  have hz76 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_mul hz75 hz75
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z77 : ℝ := Real.exp z72
  have hz77 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z77 := by
    dsimp only [z77]
    rw [exp_eq_half_square]
    convert hz76 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76] <;> ring_nf
  let z78 : ℝ := -z65
  have hz78 : RationalBound (-5298017/100000000000000) (-5298007/100000000000000) z78 := by
    dsimp only [z78]
    exact rationalBound_neg hz65 (by norm_num) (by norm_num)
  let z79 : ℝ := z59+z78
  have hz79 : RationalBound (63138617/50000000000000) (986541/781250000000) z79 := by
    dsimp only [z79]
    exact rationalBound_add hz59 hz78 (by norm_num) (by norm_num)
  let z80 : ℝ := z79*z69
  have hz80 : RationalBound (69488299/100000000000000) (17372077/25000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz79 hz69
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z65+z80
  have hz81 : RationalBound (37393153/50000000000000) (2991453/4000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_add hz65 hz80 (by norm_num) (by norm_num)
  let z82 : ℝ := 20
  have hz82 : RationalBound 20 20 z82 := by
    dsimp only [z82]
    constructor <;> norm_num
  let z83 : ℝ := z82*z45
  have hz83 : RationalBound (454517825841/5000000000000) (454517825843/5000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_mul hz82 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z83*z77
  have hz84 : RationalBound (189343673223/12500000000000) (23667959153/1562500000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz83 hz77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := 1/z38
  have hz85 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z86 : ℝ := z84*z85
  have hz86 : RationalBound (73082403/50000000000000) (146164811/100000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_mul hz84 hz85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z2*z2
  have hz87 : RationalBound (1/25) (1/25) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z17
  have hz88 : RationalBound (69869433/1250000) (139738869/2500000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z24+z88
  have hz89 : RationalBound (1133405441467693/20000000000000) (1133405468622981/20000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_add hz24 hz88 (by norm_num) (by norm_num)
  let z90 : ℝ := z4*z18
  have hz90 : RationalBound (-98605719/1000000) (-9860571/100000) z90 := by
    dsimp only [z90]
    exact rationalBound_mul hz4 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z91 : ℝ := z89+z90
  have hz91 : RationalBound (-838708938532307/20000000000000) (-838708731377019/20000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_add hz89 hz90 (by norm_num) (by norm_num)
  let z92 : ℝ := z91*z91
  have hz92 : RationalBound (175858084022012153/100000000000000) (175858170893497281/100000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := z5*z5
  have hz93 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z94 : ℝ := 1/z93
  have hz94 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_inv_pos hz93 (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := z92*z94
  have hz95 : RationalBound (994672420938707/5000000000000) (9946729122940523/50000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz92 hz94
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := z3*z10
  have hz96 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := z96*z67
  have hz97 : RationalBound (-26786250537/10000000000000) (-3348281317/1250000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_mul hz96 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z98 : ℝ := Real.exp z97
  have hz98 : RationalBound (24933123981533/25000000000000) (99732495926143/100000000000000) z98 := by
    dsimp only [z98]
    exact rationalBound_exp hz97 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z99 : ℝ := 1
  have hz99 : RationalBound 1 1 z99 := by
    dsimp only [z99]
    constructor <;> norm_num
  let z100 : ℝ := -z98
  have hz100 : RationalBound (-99732495926143/100000000000000) (-24933123981533/25000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_neg hz98 (by norm_num) (by norm_num)
  let z101 : ℝ := z99+z100
  have hz101 : RationalBound (267504073857/100000000000000) (66876018467/25000000000000) z101 := by
    dsimp only [z101]
    exact rationalBound_add hz99 hz100 (by norm_num) (by norm_num)
  let z102 : ℝ := -z96
  have hz102 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z102 := by
    dsimp only [z102]
    exact rationalBound_neg hz96 (by norm_num) (by norm_num)
  let z103 : ℝ := 1/z102
  have hz103 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z103 := by
    dsimp only [z103]
    exact rationalBound_inv_pos hz102 (by norm_num) (by norm_num) (by norm_num)
  let z104 : ℝ := z101*z103
  have hz104 : RationalBound (9986618824739/100000000000000) (2496654706381/25000000000000) z104 := by
    dsimp only [z104]
    exact rationalBound_mul hz101 hz103
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z105 : ℝ := z3*z16
  have hz105 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z105 := by
    dsimp only [z105]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z106 : ℝ := z105*z67
  have hz106 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z106 := by
    dsimp only [z106]
    exact rationalBound_mul hz105 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z107 : ℝ := Real.exp z106
  have hz107 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z107 := by
    dsimp only [z107]
    exact rationalBound_exp hz106 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z108 : ℝ := -z107
  have hz108 : RationalBound (-27514183366097/50000000000000) (-13757091683047/25000000000000) z108 := by
    dsimp only [z108]
    exact rationalBound_neg hz107 (by norm_num) (by norm_num)
  let z109 : ℝ := z99+z108
  have hz109 : RationalBound (22485816633903/50000000000000) (11242908316953/25000000000000) z109 := by
    dsimp only [z109]
    exact rationalBound_add hz99 hz108 (by norm_num) (by norm_num)
  let z110 : ℝ := -z105
  have hz110 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z110 := by
    dsimp only [z110]
    exact rationalBound_neg hz105 (by norm_num) (by norm_num)
  let z111 : ℝ := 1/z110
  have hz111 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z111 := by
    dsimp only [z111]
    exact rationalBound_inv_pos hz110 (by norm_num) (by norm_num) (by norm_num)
  let z112 : ℝ := z109*z111
  have hz112 : RationalBound (7528883973361/100000000000000) (1505776794673/20000000000000) z112 := by
    dsimp only [z112]
    exact rationalBound_mul hz109 hz111
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z113 : ℝ := (-3)
  have hz113 : RationalBound (-3) (-3) z113 := by
    dsimp only [z113]
    constructor <;> norm_num
  let z114 : ℝ := z113*z67
  have hz114 : RationalBound (-3/10) (-3/10) z114 := by
    dsimp only [z114]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z115 : ℝ := Real.exp z114
  have hz115 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z115 := by
    dsimp only [z115]
    exact rationalBound_exp hz114 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z116 : ℝ := -z115
  have hz116 : RationalBound (-18520455517043/25000000000000) (-74081822068171/100000000000000) z116 := by
    dsimp only [z116]
    exact rationalBound_neg hz115 (by norm_num) (by norm_num)
  let z117 : ℝ := z99+z116
  have hz117 : RationalBound (6479544482957/25000000000000) (25918177931829/100000000000000) z117 := by
    dsimp only [z117]
    exact rationalBound_add hz99 hz116 (by norm_num) (by norm_num)
  let z118 : ℝ := -z113
  have hz118 : RationalBound 3 3 z118 := by
    dsimp only [z118]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z119 : ℝ := 1/z118
  have hz119 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z119 := by
    dsimp only [z119]
    exact rationalBound_inv_pos hz118 (by norm_num) (by norm_num) (by norm_num)
  let z120 : ℝ := z117*z119
  have hz120 : RationalBound (4319696321971/50000000000000) (1079924080493/12500000000000) z120 := by
    dsimp only [z120]
    exact rationalBound_mul hz117 hz119
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z121 : ℝ := (9/4)
  have hz121 : RationalBound (9/4) (9/4) z121 := by
    dsimp only [z121]
    constructor <;> norm_num
  let z122 : ℝ := z121*z104
  have hz122 : RationalBound (11234946177831/50000000000000) (22469892357429/100000000000000) z122 := by
    dsimp only [z122]
    exact rationalBound_mul hz121 hz104
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z123 : ℝ := z122*z112
  have hz123 : RationalBound (422933031099/25000000000000) (1691732124531/100000000000000) z123 := by
    dsimp only [z123]
    exact rationalBound_mul hz122 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z124 : ℝ := z104*z112
  have hz124 : RationalBound (46992559011/6250000000000) (187970236059/25000000000000) z124 := by
    dsimp only [z124]
    exact rationalBound_mul hz104 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z125 : ℝ := z120*z120
  have hz125 : RationalBound (746391052561/100000000000000) (746391052563/100000000000000) z125 := by
    dsimp only [z125]
    exact rationalBound_mul hz120 hz120
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z126 : ℝ := -z125
  have hz126 : RationalBound (-746391052563/100000000000000) (-746391052561/100000000000000) z126 := by
    dsimp only [z126]
    exact rationalBound_neg hz125 (by norm_num) (by norm_num)
  let z127 : ℝ := z124+z126
  have hz127 : RationalBound (5489891613/100000000000000) (219595667/4000000000000) z127 := by
    dsimp only [z127]
    exact rationalBound_add hz124 hz126 (by norm_num) (by norm_num)
  let z128 : ℝ := z95*z127
  have hz128 : RationalBound (546064378139/50000000000000) (1092129308111/100000000000000) z128 := by
    dsimp only [z128]
    exact rationalBound_mul hz95 hz127
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z129 : ℝ := z123+z128
  have hz129 : RationalBound (1391930440337/50000000000000) (1391930716321/50000000000000) z129 := by
    dsimp only [z129]
    exact rationalBound_add hz123 hz128 (by norm_num) (by norm_num)
  let z130 : ℝ := z113*z67
  have hz130 : RationalBound (-3/10) (-3/10) z130 := by
    dsimp only [z130]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z131 : ℝ := Real.exp z130
  have hz131 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z131 := by
    dsimp only [z131]
    exact rationalBound_exp hz130 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z132 : ℝ := z99+z131
  have hz132 : RationalBound (174081822068171/100000000000000) (43520455517043/25000000000000) z132 := by
    dsimp only [z132]
    exact rationalBound_add hz99 hz131 (by norm_num) (by norm_num)
  let z133 : ℝ := z132*z132
  have hz133 : RationalBound (303044807745743/100000000000000) (303044807745747/100000000000000) z133 := by
    dsimp only [z133]
    exact rationalBound_mul hz132 hz132
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z134 : ℝ := 4
  have hz134 : RationalBound 4 4 z134 := by
    dsimp only [z134]
    constructor <;> norm_num
  let z135 : ℝ := z134*z129
  have hz135 : RationalBound (1391930440337/12500000000000) (1391930716321/12500000000000) z135 := by
    dsimp only [z135]
    exact rationalBound_mul hz134 hz129
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z136 : ℝ := -z135
  have hz136 : RationalBound (-1391930716321/12500000000000) (-1391930440337/12500000000000) z136 := by
    dsimp only [z136]
    exact rationalBound_neg hz135 (by norm_num) (by norm_num)
  let z137 : ℝ := z133+z136
  have hz137 : RationalBound (11676374480607/4000000000000) (291909364223051/100000000000000) z137 := by
    dsimp only [z137]
    exact rationalBound_add hz133 hz136 (by norm_num) (by norm_num)
  let z138 : ℝ := z3*z10
  have hz138 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z138 := by
    dsimp only [z138]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z139 : ℝ := z138*z71
  have hz139 : RationalBound (-80358751611/10000000000000) (-10044843951/1250000000000) z139 := by
    dsimp only [z139]
    exact rationalBound_mul hz138 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z140 : ℝ := Real.exp z139
  have hz140 : RationalBound (99199632617067/100000000000000) (49599816308549/50000000000000) z140 := by
    dsimp only [z140]
    exact rationalBound_exp hz139 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z141 : ℝ := -z140
  have hz141 : RationalBound (-49599816308549/50000000000000) (-99199632617067/100000000000000) z141 := by
    dsimp only [z141]
    exact rationalBound_neg hz140 (by norm_num) (by norm_num)
  let z142 : ℝ := z99+z141
  have hz142 : RationalBound (400183691451/50000000000000) (800367382933/100000000000000) z142 := by
    dsimp only [z142]
    exact rationalBound_add hz99 hz141 (by norm_num) (by norm_num)
  let z143 : ℝ := -z138
  have hz143 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z143 := by
    dsimp only [z143]
    exact rationalBound_neg hz138 (by norm_num) (by norm_num)
  let z144 : ℝ := 1/z143
  have hz144 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z144 := by
    dsimp only [z144]
    exact rationalBound_inv_pos hz143 (by norm_num) (by norm_num) (by norm_num)
  let z145 : ℝ := z142*z144
  have hz145 : RationalBound (3734973012537/12500000000000) (29879784102569/100000000000000) z145 := by
    dsimp only [z145]
    exact rationalBound_mul hz142 hz144
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z146 : ℝ := z3*z16
  have hz146 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z146 := by
    dsimp only [z146]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z147 : ℝ := z146*z71
  have hz147 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z147 := by
    dsimp only [z147]
    exact rationalBound_mul hz146 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z148 : ℝ := 1/z3
  have hz148 : RationalBound (1/2) (1/2) z148 := by
    dsimp only [z148]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z149 : ℝ := z147*z148
  have hz149 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z149 := by
    dsimp only [z149]
    exact rationalBound_mul hz147 hz148
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z150 : ℝ := Real.exp z149
  have hz150 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z150 := by
    dsimp only [z150]
    exact rationalBound_exp hz149 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z151 : ℝ := z150*z150
  have hz151 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z151 := by
    dsimp only [z151]
    exact rationalBound_mul hz150 hz150
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z152 : ℝ := Real.exp z147
  have hz152 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z152 := by
    dsimp only [z152]
    rw [exp_eq_half_square]
    convert hz151 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151] <;> ring_nf
  let z153 : ℝ := -z152
  have hz153 : RationalBound (-16663256088829/100000000000000) (-8331628044411/50000000000000) z153 := by
    dsimp only [z153]
    exact rationalBound_neg hz152 (by norm_num) (by norm_num)
  let z154 : ℝ := z99+z153
  have hz154 : RationalBound (83336743911171/100000000000000) (41668371955589/50000000000000) z154 := by
    dsimp only [z154]
    exact rationalBound_add hz99 hz153 (by norm_num) (by norm_num)
  let z155 : ℝ := -z146
  have hz155 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z155 := by
    dsimp only [z155]
    exact rationalBound_neg hz146 (by norm_num) (by norm_num)
  let z156 : ℝ := 1/z155
  have hz156 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z156 := by
    dsimp only [z156]
    exact rationalBound_inv_pos hz155 (by norm_num) (by norm_num) (by norm_num)
  let z157 : ℝ := z154*z156
  have hz157 : RationalBound (13951743133023/100000000000000) (13951743133029/100000000000000) z157 := by
    dsimp only [z157]
    exact rationalBound_mul hz154 hz156
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z158 : ℝ := z113*z71
  have hz158 : RationalBound (-9/10) (-9/10) z158 := by
    dsimp only [z158]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z159 : ℝ := Real.exp z158
  have hz159 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z159 := by
    dsimp only [z159]
    exact rationalBound_exp hz158 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z160 : ℝ := -z159
  have hz160 : RationalBound (-2032848298703/5000000000000) (-40656965974059/100000000000000) z160 := by
    dsimp only [z160]
    exact rationalBound_neg hz159 (by norm_num) (by norm_num)
  let z161 : ℝ := z99+z160
  have hz161 : RationalBound (2967151701297/5000000000000) (59343034025941/100000000000000) z161 := by
    dsimp only [z161]
    exact rationalBound_add hz99 hz160 (by norm_num) (by norm_num)
  let z162 : ℝ := -z113
  have hz162 : RationalBound 3 3 z162 := by
    dsimp only [z162]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z163 : ℝ := 1/z162
  have hz163 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z163 := by
    dsimp only [z163]
    exact rationalBound_inv_pos hz162 (by norm_num) (by norm_num) (by norm_num)
  let z164 : ℝ := z161*z163
  have hz164 : RationalBound (19781011341979/100000000000000) (19781011341981/100000000000000) z164 := by
    dsimp only [z164]
    exact rationalBound_mul hz161 hz163
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z165 : ℝ := z121*z145
  have hz165 : RationalBound (33614757112833/50000000000000) (67229514230781/100000000000000) z165 := by
    dsimp only [z165]
    exact rationalBound_mul hz121 hz145
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z166 : ℝ := z165*z157
  have hz166 : RationalBound (1172461141793/12500000000000) (4689844567531/50000000000000) z166 := by
    dsimp only [z166]
    exact rationalBound_mul hz165 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z167 : ℝ := z145*z157
  have hz167 : RationalBound (33350005811/800000000000) (833750145339/20000000000000) z167 := by
    dsimp only [z167]
    exact rationalBound_mul hz145 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z168 : ℝ := z164*z164
  have hz168 : RationalBound (782576819423/20000000000000) (978221024279/25000000000000) z168 := by
    dsimp only [z168]
    exact rationalBound_mul hz164 hz164
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z169 : ℝ := -z168
  have hz169 : RationalBound (-978221024279/25000000000000) (-782576819423/20000000000000) z169 := by
    dsimp only [z169]
    exact rationalBound_neg hz168 (by norm_num) (by norm_num)
  let z170 : ℝ := z167+z169
  have hz170 : RationalBound (255866629259/100000000000000) (12793331479/5000000000000) z170 := by
    dsimp only [z170]
    exact rationalBound_add hz167 hz169 (by norm_num) (by norm_num)
  let z171 : ℝ := z95*z170
  have hz171 : RationalBound (10180139182499/20000000000000) (50900721120641/100000000000000) z171 := by
    dsimp only [z171]
    exact rationalBound_mul hz95 hz170
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z172 : ℝ := z166+z171
  have hz172 : RationalBound (60280385046839/100000000000000) (60280410255703/100000000000000) z172 := by
    dsimp only [z172]
    exact rationalBound_add hz166 hz171 (by norm_num) (by norm_num)
  let z173 : ℝ := z113*z71
  have hz173 : RationalBound (-9/10) (-9/10) z173 := by
    dsimp only [z173]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z174 : ℝ := Real.exp z173
  have hz174 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z174 := by
    dsimp only [z174]
    exact rationalBound_exp hz173 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z175 : ℝ := z99+z174
  have hz175 : RationalBound (140656965974059/100000000000000) (7032848298703/5000000000000) z175 := by
    dsimp only [z175]
    exact rationalBound_add hz99 hz174 (by norm_num) (by norm_num)
  let z176 : ℝ := z175*z175
  have hz176 : RationalBound (7913752830811/4000000000000) (197843820770279/100000000000000) z176 := by
    dsimp only [z176]
    exact rationalBound_mul hz175 hz175
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z177 : ℝ := z134*z172
  have hz177 : RationalBound (60280385046839/25000000000000) (60280410255703/25000000000000) z177 := by
    dsimp only [z177]
    exact rationalBound_mul hz134 hz172
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z178 : ℝ := -z177
  have hz178 : RationalBound (-60280410255703/25000000000000) (-60280385046839/25000000000000) z178 := by
    dsimp only [z178]
    exact rationalBound_neg hz177 (by norm_num) (by norm_num)
  let z179 : ℝ := z176+z178
  have hz179 : RationalBound (-43277820252537/100000000000000) (-43277719417077/100000000000000) z179 := by
    dsimp only [z179]
    exact rationalBound_add hz176 hz178 (by norm_num) (by norm_num)
  have hVpos : 0 < z38 := by linarith only [hz38.1]
  have hU : qsiActualSlowUpperSq (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
      (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) (1/10) = z81 := by
    rw [qsiActualSlowUpperSq_eq hmu hlight hVpos.ne']
    norm_num only [show (2*(1:ℝ)+1)=3 by norm_num]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW1 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (1/10) = z137 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(1/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)-qsiH (-3) (1/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW3 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (3/10) = z179 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(3/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)-qsiH (-3) (3/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  refine ⟨hVpos, ?_, ?_, ?_, ?_, ?_⟩
  · have hbound : z65 ≤ z59 := by linarith only [hz65.2,hz59.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf
  · rw [hU]
    linarith only [hz81.2]
  · rw [hW1]
    linarith only [hz137.1]
  · rw [hW3]
    linarith only [hz179.2]
  · have hbound : (7/5)*(1/1000000) ≤ z86 := by linarith only [hz86.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf

end Mukanov
