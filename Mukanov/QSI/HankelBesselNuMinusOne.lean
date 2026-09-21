import Mukanov.QSI.HankelGammaNu
import Mukanov.QSI.HankelGammaTwoMinusNu

namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNuMinusOne_bound : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000)
    (qsiBesselJ (qsiHankelOrder (1/5)-1) (1/10)) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.Gamma z0
  have hz1 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiGammaNu_bound
  let z2 : ℝ := Real.Gamma (2-z0)
  have hz2 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact qsiGammaTwoMinusNu_bound
  let z3 : ℝ := Real.log 20
  have hz3 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    exact qsiHankelBenchmark_constants.2.2.2
  let z4 : ℝ := 1/z1
  have hz4 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_inv_pos hz1 (by norm_num) (by norm_num) (by norm_num)
  let z5 : ℝ := 1/z2
  have hz5 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_inv_pos hz2 (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := 1
  have hz6 : RationalBound 1 1 z6 := by
    dsimp only [z6]
    constructor <;> norm_num
  let z7 : ℝ := -z6
  have hz7 : RationalBound (-1) (-1) z7 := by
    dsimp only [z7]
    exact rationalBound_neg hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := z0+z7
  have hz8 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_add hz0 hz7 (by norm_num) (by norm_num)
  let z9 : ℝ := (-1/400)
  have hz9 : RationalBound (-1/400) (-1/400) z9 := by
    dsimp only [z9]
    constructor <;> norm_num
  let z10 : ℝ := real0F1Term z0 z9 0
  have hz10 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z10 := by
    dsimp only [z10]
    rw [real0F1Term_zero]
    convert hz4 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]) <;> ring_nf
  let z11 : ℝ := besselPartial z0 z9 0
  have hz11 : RationalBound 0 0 z11 := by
    dsimp only [z11]
    simp [RationalBound]
  let z12 : ℝ := z11+z10
  have hz12 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z12 := by
    dsimp only [z12]
    exact rationalBound_add hz11 hz10 (by norm_num) (by norm_num)
  let z13 : ℝ := besselPartial z0 z9 1
  have hz13 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z13 := by
    dsimp only [z13]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz12 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12]) <;> ring_nf
  let z14 : ℝ := 0
  have hz14 : RationalBound 0 0 z14 := by
    dsimp only [z14]
    constructor <;> norm_num
  let z15 : ℝ := z0+z14
  have hz15 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_add hz0 hz14 (by norm_num) (by norm_num)
  let z16 : ℝ := z6*z15
  have hz16 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    exact rationalBound_mul hz6 hz15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z17 : ℝ := z10*z9
  have hz17 : RationalBound (-56441786731418744102310905334221/20000000000000000000000000000000000) (-141104466825361184895379508078279/50000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz10 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := 1/z16
  have hz18 : RationalBound (67267279399631246708651620877517631/100000000000000000000000000000000000) (67267279399631246708651620877517633/100000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_inv_pos hz16 (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z17*z18
  have hz19 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz17 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := real0F1Term z0 z9 1
  have hz20 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z0 z9 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz19 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19]) <;> ring_nf
  let z21 : ℝ := z13+z20
  have hz21 : RationalBound (11269373918839511070013858366664007/10000000000000000000000000000000000) (112693739190947936822747675807853493/100000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_add hz13 hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := besselPartial z0 z9 2
  have hz22 : RationalBound (11269373918839511070013858366664007/10000000000000000000000000000000000) (112693739190947936822747675807853493/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz21 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21]) <;> ring_nf
  let z23 : ℝ := 2
  have hz23 : RationalBound 2 2 z23 := by
    dsimp only [z23]
    constructor <;> norm_num
  let z24 : ℝ := z0+z6
  have hz24 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_add hz0 hz6 (by norm_num) (by norm_num)
  let z25 : ℝ := z23*z24
  have hz25 : RationalBound (124330343736592527613060041069656983/25000000000000000000000000000000000) (248660687473185055226120082139313967/50000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    exact rationalBound_mul hz23 hz24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z26 : ℝ := z20*z9
  have hz26 : RationalBound (47458567972387845468533715147/10000000000000000000000000000000000) (474585679734593040412556989959/100000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_mul hz20 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := 1/z25
  have hz27 : RationalBound (10053861048178730418619851681676439/50000000000000000000000000000000000) (20107722096357460837239703363352879/100000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_inv_pos hz25 (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z26*z27
  have hz28 : RationalBound (95428369587986557765107598727/100000000000000000000000000000000000) (47714184795070508443456472463/50000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz26 hz27
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := real0F1Term z0 z9 2
  have hz29 : RationalBound (95428369587986557765107598727/100000000000000000000000000000000000) (47714184795070508443456472463/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z0 z9 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz28 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28]) <;> ring_nf
  let z30 : ℝ := z22+z29
  have hz30 : RationalBound (112693834616764698686696348774238797/100000000000000000000000000000000000) (112693834619317526963764562720798419/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_add hz22 hz29 (by norm_num) (by norm_num)
  let z31 : ℝ := besselPartial z0 z9 3
  have hz31 : RationalBound (112693834616764698686696348774238797/100000000000000000000000000000000000) (112693834619317526963764562720798419/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := 3
  have hz32 : RationalBound 3 3 z32 := by
    dsimp only [z32]
    constructor <;> norm_num
  let z33 : ℝ := z0+z23
  have hz33 : RationalBound (174330343736592527613060041069656983/50000000000000000000000000000000000) (348660687473185055226120082139313967/100000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    exact rationalBound_add hz0 hz23 (by norm_num) (by norm_num)
  let z34 : ℝ := z32*z33
  have hz34 : RationalBound (522991031209777582839180123208970949/50000000000000000000000000000000000) (1045982062419555165678360246417941901/100000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz32 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := z29*z9
  have hz35 : RationalBound (-238570923975352542217282363/100000000000000000000000000000000000) (-59642730992491598603192249/25000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_mul hz29 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := 1/z34
  have hz36 : RationalBound (2390098348548181786493478485134359/25000000000000000000000000000000000) (9560393394192727145973913940537437/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_inv_pos hz34 (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z35*z36
  have hz37 : RationalBound (-11404159428102078783626709/50000000000000000000000000000000000) (-1425519928480576290521829/6250000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz35 hz36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := real0F1Term z0 z9 3
  have hz38 : RationalBound (-11404159428102078783626709/50000000000000000000000000000000000) (-1425519928480576290521829/6250000000000000000000000000000000) z38 := by
    dsimp only [z38]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z0 z9 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz37 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37]) <;> ring_nf
  let z39 : ℝ := z31+z38
  have hz39 : RationalBound (112693834593956379830492191206985379/100000000000000000000000000000000000) (22538766919301841621615068414489831/20000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_add hz31 hz38 (by norm_num) (by norm_num)
  let z40 : ℝ := besselPartial z0 z9 4
  have hz40 : RationalBound (112693834593956379830492191206985379/100000000000000000000000000000000000) (22538766919301841621615068414489831/20000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := 4
  have hz41 : RationalBound 4 4 z41 := by
    dsimp only [z41]
    constructor <;> norm_num
  let z42 : ℝ := z0+z32
  have hz42 : RationalBound (224330343736592527613060041069656983/50000000000000000000000000000000000) (448660687473185055226120082139313967/100000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_add hz0 hz32 (by norm_num) (by norm_num)
  let z43 : ℝ := z41*z42
  have hz43 : RationalBound (224330343736592527613060041069656983/12500000000000000000000000000000000) (448660687473185055226120082139313967/25000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_mul hz41 hz42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z44 : ℝ := z38*z9
  have hz44 : RationalBound (57020797139223051620873/100000000000000000000000000000000000) (28510398570255196959067/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz38 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := 1/z43
  have hz45 : RationalBound (5572139636480668069730482984561341/100000000000000000000000000000000000) (2786069818240334034865241492280671/50000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_inv_pos hz43 (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z44*z45
  have hz46 : RationalBound (3177278438431882526769/100000000000000000000000000000000000) (3177278438503615037173/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz44 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := real0F1Term z0 z9 4
  have hz47 : RationalBound (3177278438431882526769/100000000000000000000000000000000000) (3177278438503615037173/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z0 z9 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz46 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46]) <;> ring_nf
  let z48 : ℝ := z40+z47
  have hz48 : RationalBound (28173458648489889277232655772378037/25000000000000000000000000000000000) (14086729324564048173314230710935791/12500000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_add hz40 hz47 (by norm_num) (by norm_num)
  let z49 : ℝ := besselPartial z0 z9 5
  have hz49 : RationalBound (28173458648489889277232655772378037/25000000000000000000000000000000000) (14086729324564048173314230710935791/12500000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := 5
  have hz50 : RationalBound 5 5 z50 := by
    dsimp only [z50]
    constructor <;> norm_num
  let z51 : ℝ := z0+z41
  have hz51 : RationalBound (274330343736592527613060041069656983/50000000000000000000000000000000000) (548660687473185055226120082139313967/100000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_add hz0 hz41 (by norm_num) (by norm_num)
  let z52 : ℝ := z50*z51
  have hz52 : RationalBound (274330343736592527613060041069656983/10000000000000000000000000000000000) (548660687473185055226120082139313967/20000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_mul hz50 hz51
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z53 : ℝ := z47*z9
  have hz53 : RationalBound (-7943196096259037593/100000000000000000000000000000000000) (-1985799024019926579/25000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz47 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := 1/z52
  have hz54 : RationalBound (3645240210686221098968526727493633/100000000000000000000000000000000000) (1822620105343110549484263363746817/50000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_inv_pos hz52 (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z53*z54
  have hz55 : RationalBound (-36193572264311579/12500000000000000000000000000000000) (-11581943124318223/4000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz53 hz54
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := real0F1Term z0 z9 5
  have hz56 : RationalBound (-36193572264311579/12500000000000000000000000000000000) (-11581943124318223/4000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z0 z9 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz55 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55]) <;> ring_nf
  let z57 : ℝ := z49+z56
  have hz57 : RationalBound (28173458648489889204845511243754879/25000000000000000000000000000000000) (112693834596512385096965267579530753/100000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_add hz49 hz56 (by norm_num) (by norm_num)
  let z58 : ℝ := besselPartial z0 z9 6
  have hz58 : RationalBound (28173458648489889204845511243754879/25000000000000000000000000000000000) (112693834596512385096965267579530753/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := 6
  have hz59 : RationalBound 6 6 z59 := by
    dsimp only [z59]
    constructor <;> norm_num
  let z60 : ℝ := z0+z50
  have hz60 : RationalBound (324330343736592527613060041069656983/50000000000000000000000000000000000) (648660687473185055226120082139313967/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    exact rationalBound_add hz0 hz50 (by norm_num) (by norm_num)
  let z61 : ℝ := z59*z60
  have hz61 : RationalBound (972991031209777582839180123208970949/25000000000000000000000000000000000) (1945982062419555165678360246417941901/50000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    exact rationalBound_mul hz59 hz60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z62 : ℝ := z56*z9
  have hz62 : RationalBound (5655245666171/781250000000000000000000000000000) (90483930660779/12500000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz56 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := 1/z61
  have hz63 : RationalBound (32117459460181269633417427038603/1250000000000000000000000000000000) (2569396756814501570673394163088241/100000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_inv_pos hz61 (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z62*z63
  have hz64 : RationalBound (1859912943827/10000000000000000000000000000000000) (18599129438691/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz62 hz63
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := real0F1Term z0 z9 6
  have hz65 : RationalBound (1859912943827/10000000000000000000000000000000000) (18599129438691/100000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z0 z9 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz64 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64]) <;> ring_nf
  let z66 : ℝ := z58+z65
  have hz66 : RationalBound (56346917296979778409700322052228893/50000000000000000000000000000000000) (28173458649128096274245966677242361/25000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_add hz58 hz65 (by norm_num) (by norm_num)
  let z67 : ℝ := besselPartial z0 z9 7
  have hz67 : RationalBound (56346917296979778409700322052228893/50000000000000000000000000000000000) (28173458649128096274245966677242361/25000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := 7
  have hz68 : RationalBound 7 7 z68 := by
    dsimp only [z68]
    constructor <;> norm_num
  let z69 : ℝ := z0+z59
  have hz69 : RationalBound (374330343736592527613060041069656983/50000000000000000000000000000000000) (748660687473185055226120082139313967/100000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_add hz0 hz59 (by norm_num) (by norm_num)
  let z70 : ℝ := z68*z69
  have hz70 : RationalBound (2620312406156147693291420287487598881/50000000000000000000000000000000000) (5240624812312295386582840574975197769/100000000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_mul hz68 hz69
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := z65*z9
  have hz71 : RationalBound (-46497823597/100000000000000000000000000000000000) (-9299564719/20000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz65 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := 1/z70
  have hz72 : RationalBound (954084709184490222749503060628009/50000000000000000000000000000000000) (1908169418368980445499006121256019/100000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_inv_pos hz70 (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z71*z72
  have hz73 : RationalBound (-887257251/100000000000000000000000000000000000) (-3549029/400000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz71 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := real0F1Term z0 z9 7
  have hz74 : RationalBound (-887257251/100000000000000000000000000000000000) (-3549029/400000000000000000000000000000000) z74 := by
    dsimp only [z74]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z0 z9 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz73 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73]) <;> ring_nf
  let z75 : ℝ := z67+z74
  have hz75 : RationalBound (22538766918791911363880128643440107/20000000000000000000000000000000000) (56346917298256192548491932910856097/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_add hz67 hz74 (by norm_num) (by norm_num)
  let z76 : ℝ := besselPartial z0 z9 8
  have hz76 : RationalBound (22538766918791911363880128643440107/20000000000000000000000000000000000) (56346917298256192548491932910856097/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := 8
  have hz77 : RationalBound 8 8 z77 := by
    dsimp only [z77]
    constructor <;> norm_num
  let z78 : ℝ := z0+z68
  have hz78 : RationalBound (424330343736592527613060041069656983/50000000000000000000000000000000000) (848660687473185055226120082139313967/100000000000000000000000000000000000) z78 := by
    dsimp only [z78]
    exact rationalBound_add hz0 hz68 (by norm_num) (by norm_num)
  let z79 : ℝ := z77*z78
  have hz79 : RationalBound (424330343736592527613060041069656983/6250000000000000000000000000000000) (848660687473185055226120082139313967/12500000000000000000000000000000000) z79 := by
    dsimp only [z79]
    exact rationalBound_mul hz77 hz78
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z80 : ℝ := z74*z9
  have hz80 : RationalBound (2218143/100000000000000000000000000000000000) (69317/3125000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz74 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := 1/z79
  have hz81 : RationalBound (73645452090031917179669790267777/5000000000000000000000000000000000) (1472909041800638343593395805355541/100000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_inv_pos hz79 (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z80*z81
  have hz82 : RationalBound (32671/100000000000000000000000000000000000) (1021/3125000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz80 hz81
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := real0F1Term z0 z9 8
  have hz83 : RationalBound (32671/100000000000000000000000000000000000) (1021/3125000000000000000000000000000000) z83 := by
    dsimp only [z83]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z0 z9 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz82 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82]) <;> ring_nf
  let z84 : ℝ := real0F1 z0 z9
  have hz84 : RationalBound (112693834593959556819400643217135191/100000000000000000000000000000000000) (56346917298256192548491932910888769/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_of_error (e := (1021/1562500000000000000000000000000000)) hz76 (by
      have h := real0F1_truncation (a := z0) (x := z9)
        (by linarith only [hz0.1]) (by norm_num [z9]) (N := 8) (by norm_num)
      have ht : |z83| ≤ (1021/3125000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz83.1,hz83.2]
      change |real0F1 z0 z9-z76| ≤ 2*|z83| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z85 : ℝ := -z8
  have hz85 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_neg hz8 (by norm_num) (by norm_num)
  let z86 : ℝ := z85*z3
  have hz86 : RationalBound (-145774391916744874636686170073444341/100000000000000000000000000000000000) (-5830975676669794985467438668239883/4000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_mul hz85 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z86/2
  have hz87 : RationalBound (-72887195958372437318343085036722171/100000000000000000000000000000000000) (-72887195958372437318342983352998537/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    constructor <;> linarith only [hz86.1,hz86.2]
  let z88 : ℝ := Real.exp z87
  have hz88 : RationalBound (12061322740798171747461532861497903/25000000000000000000000000000000000) (48245290963192687100991823321508591/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_exp hz87 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z89 : ℝ := z88*z88
  have hz89 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_mul hz88 hz88
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z90 : ℝ := Real.exp z86
  have hz90 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    rw [exp_eq_half_square]
    exact hz89
  let z91 : ℝ := (1/20 : ℝ)^z8
  have hz91 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    rw [one_twentieth_rpow]
    convert hz90 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90]) <;> ring_nf
  let z92 : ℝ := z91*z84
  have hz92 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz84
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := qsiBesselJ z8 (1/10)
  have hz93 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z93 := by
    dsimp only [z93]
    unfold qsiBesselJ
    norm_num only
    convert hz92 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92]) <;> ring_nf
  exact hz93

end Mukanov
