import Mukanov.QSI.HankelGammaNu
import Mukanov.QSI.HankelGammaTwoMinusNu

namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNegNu_bound : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000)
    (qsiBesselJ (-(qsiHankelOrder (1/5))) (1/10)) := by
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
  let z6 : ℝ := -z0
  have hz6 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z7 : ℝ := 1
  have hz7 : RationalBound 1 1 z7 := by
    dsimp only [z7]
    constructor <;> norm_num
  let z8 : ℝ := -z0
  have hz8 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z9 : ℝ := z7+z8
  have hz9 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_add hz7 hz8 (by norm_num) (by norm_num)
  let z10 : ℝ := z9*z5
  have hz10 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact rationalBound_mul hz9 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z11 : ℝ := (-1/400)
  have hz11 : RationalBound (-1/400) (-1/400) z11 := by
    dsimp only [z11]
    constructor <;> norm_num
  let z12 : ℝ := real0F1Term z9 z11 0
  have hz12 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z12 := by
    dsimp only [z12]
    rw [real0F1Term_zero]
    rw [real_Gamma_reciprocal_recurrence z9]
    convert hz10 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11]) <;> ring_nf
  let z13 : ℝ := besselPartial z9 z11 0
  have hz13 : RationalBound 0 0 z13 := by
    dsimp only [z13]
    simp [RationalBound]
  let z14 : ℝ := z13+z12
  have hz14 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z14 := by
    dsimp only [z14]
    exact rationalBound_add hz13 hz12 (by norm_num) (by norm_num)
  let z15 : ℝ := besselPartial z9 z11 1
  have hz15 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz14 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14]) <;> ring_nf
  let z16 : ℝ := 0
  have hz16 : RationalBound 0 0 z16 := by
    dsimp only [z16]
    constructor <;> norm_num
  let z17 : ℝ := z9+z16
  have hz17 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_add hz9 hz16 (by norm_num) (by norm_num)
  let z18 : ℝ := z7*z17
  have hz18 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz7 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z12*z11
  have hz19 : RationalBound (70432782011842928801835828377679/100000000000000000000000000000000000) (35216391006329250742106191133583/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz12 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := 1/z18
  have hz20 : RationalBound (-41100940078212405822499187130465119/20000000000000000000000000000000000) (-20550470039106202911249593565232559/10000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_inv_neg hz18 (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := z19*z20
  have hz21 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_mul hz19 hz20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z22 : ℝ := real0F1Term z9 z11 1
  have hz22 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z9 z11 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz21 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21]) <;> ring_nf
  let z23 : ℝ := z15+z22
  have hz23 : RationalBound (-1769865967669725267230228906267727/6250000000000000000000000000000000) (-28317855482387699162535651659467349/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_add hz15 hz22 (by norm_num) (by norm_num)
  let z24 : ℝ := besselPartial z9 z11 2
  have hz24 : RationalBound (-1769865967669725267230228906267727/6250000000000000000000000000000000) (-28317855482387699162535651659467349/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz23 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23]) <;> ring_nf
  let z25 : ℝ := 2
  have hz25 : RationalBound 2 2 z25 := by
    dsimp only [z25]
    constructor <;> norm_num
  let z26 : ℝ := z9+z7
  have hz26 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_add hz9 hz7 (by norm_num) (by norm_num)
  let z27 : ℝ := z25*z26
  have hz27 : RationalBound (51339312526814944773879917860686033/50000000000000000000000000000000000) (25669656263407472386939958930343017/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz25 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z22*z11
  have hz28 : RationalBound (361856694126319104503300770989/100000000000000000000000000000000000) (45232086766313650624596747943/12500000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz22 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := 1/z27
  have hz29 : RationalBound (97391253484129903694446950318244123/100000000000000000000000000000000000) (48695626742064951847223475159122063/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_inv_pos hz27 (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z28*z29
  have hz30 : RationalBound (352416770225856043439802202209/100000000000000000000000000000000000) (352416770229936834832640476621/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz28 hz29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := real0F1Term z9 z11 2
  have hz31 : RationalBound (352416770225856043439802202209/100000000000000000000000000000000000) (352416770229936834832640476621/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z9 z11 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := z24+z31
  have hz32 : RationalBound (-28317503065945378419640222698081423/100000000000000000000000000000000000) (-3539687883202183653212602377373841/12500000000000000000000000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz24 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := besselPartial z9 z11 3
  have hz33 : RationalBound (-28317503065945378419640222698081423/100000000000000000000000000000000000) (-3539687883202183653212602377373841/12500000000000000000000000000000000) z33 := by
    dsimp only [z33]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz32 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32]) <;> ring_nf
  let z34 : ℝ := 3
  have hz34 : RationalBound 3 3 z34 := by
    dsimp only [z34]
    constructor <;> norm_num
  let z35 : ℝ := z9+z25
  have hz35 : RationalBound (151339312526814944773879917860686033/100000000000000000000000000000000000) (75669656263407472386939958930343017/50000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_add hz9 hz25 (by norm_num) (by norm_num)
  let z36 : ℝ := z34*z35
  have hz36 : RationalBound (454017937580444834321639753582058099/100000000000000000000000000000000000) (227008968790222417160819876791029051/50000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz34 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z31*z11
  have hz37 : RationalBound (-110130240696855260885200149/12500000000000000000000000000000000) (-176208385112928021719901101/20000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz31 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := 1/z36
  have hz38 : RationalBound (22025561486165196623766327056421893/100000000000000000000000000000000000) (11012780743082598311883163528210947/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_inv_pos hz36 (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := z37*z38
  have hz39 : RationalBound (-194054431036380654352579209/100000000000000000000000000000000000) (-4851360775853340282729997/2500000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz37 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := real0F1Term z9 z11 3
  have hz40 : RationalBound (-194054431036380654352579209/100000000000000000000000000000000000) (-4851360775853340282729997/2500000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z9 z11 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := z33+z40
  have hz41 : RationalBound (-3539687907499976182002609631332579/12500000000000000000000000000000000) (-1769843953729493766239651895511913/6250000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz33 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := besselPartial z9 z11 4
  have hz42 : RationalBound (-3539687907499976182002609631332579/12500000000000000000000000000000000) (-1769843953729493766239651895511913/6250000000000000000000000000000000) z42 := by
    dsimp only [z42]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz41 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41]) <;> ring_nf
  let z43 : ℝ := 4
  have hz43 : RationalBound 4 4 z43 := by
    dsimp only [z43]
    constructor <;> norm_num
  let z44 : ℝ := z9+z34
  have hz44 : RationalBound (251339312526814944773879917860686033/100000000000000000000000000000000000) (125669656263407472386939958930343017/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_add hz9 hz34 (by norm_num) (by norm_num)
  let z45 : ℝ := z43*z44
  have hz45 : RationalBound (251339312526814944773879917860686033/25000000000000000000000000000000000) (125669656263407472386939958930343017/12500000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz43 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z40*z11
  have hz46 : RationalBound (485136077585334028272999/100000000000000000000000000000000000) (485136077590951635881449/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz40 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 1/z45
  have hz47 : RationalBound (4973356485434962429533358249993781/50000000000000000000000000000000000) (9946712970869924859066716499987563/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_inv_pos hz45 (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z46*z47
  have hz48 : RationalBound (48255093155550001947269/100000000000000000000000000000000000) (48255093156108769251913/100000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz46 hz47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := real0F1Term z9 z11 4
  have hz49 : RationalBound (48255093155550001947269/100000000000000000000000000000000000) (48255093156108769251913/100000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z9 z11 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := z42+z49
  have hz50 : RationalBound (-28317503259951554362865327048713363/100000000000000000000000000000000000) (-5663500651924729033335664311787739/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz42 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := besselPartial z9 z11 5
  have hz51 : RationalBound (-28317503259951554362865327048713363/100000000000000000000000000000000000) (-5663500651924729033335664311787739/20000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz50 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50]) <;> ring_nf
  let z52 : ℝ := 5
  have hz52 : RationalBound 5 5 z52 := by
    dsimp only [z52]
    constructor <;> norm_num
  let z53 : ℝ := z9+z43
  have hz53 : RationalBound (351339312526814944773879917860686033/100000000000000000000000000000000000) (175669656263407472386939958930343017/50000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_add hz9 hz43 (by norm_num) (by norm_num)
  let z54 : ℝ := z52*z53
  have hz54 : RationalBound (351339312526814944773879917860686033/20000000000000000000000000000000000) (175669656263407472386939958930343017/10000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz52 hz53
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z49*z11
  have hz55 : RationalBound (-12063773289027192313/10000000000000000000000000000000000) (-30159433222218751217/25000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz49 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := 1/z54
  have hz56 : RationalBound (5692502742195568716332778254842597/100000000000000000000000000000000000) (2846251371097784358166389127421299/50000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz54 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z55*z56
  have hz57 : RationalBound (-3433653126450647371/50000000000000000000000000000000000) (-686730625282177513/10000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz55 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := real0F1Term z9 z11 5
  have hz58 : RationalBound (-3433653126450647371/50000000000000000000000000000000000) (-686730625282177513/10000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z9 z11 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := z51+z58
  have hz59 : RationalBound (-5663500651990312246034315990001621/20000000000000000000000000000000000) (-1132700130384946081359382975228553/4000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz51 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := besselPartial z9 z11 6
  have hz60 : RationalBound (-5663500651990312246034315990001621/20000000000000000000000000000000000) (-1132700130384946081359382975228553/4000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := 6
  have hz61 : RationalBound 6 6 z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z9+z52
  have hz62 : RationalBound (451339312526814944773879917860686033/100000000000000000000000000000000000) (225669656263407472386939958930343017/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_add hz9 hz52 (by norm_num) (by norm_num)
  let z63 : ℝ := z61*z62
  have hz63 : RationalBound (1354017937580444834321639753582058099/50000000000000000000000000000000000) (677008968790222417160819876791029051/25000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz61 hz62
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z58*z11
  have hz64 : RationalBound (17168265632054437/100000000000000000000000000000000000) (17168265632253237/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz58 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := 1/z63
  have hz65 : RationalBound (3692713265626837600996942301170533/100000000000000000000000000000000000) (1846356632813418800498471150585267/50000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z64*z65
  have hz66 : RationalBound (633974822472927/100000000000000000000000000000000000) (633974822480269/100000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz64 hz65
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := real0F1Term z9 z11 6
  have hz67 : RationalBound (633974822472927/100000000000000000000000000000000000) (633974822480269/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z9 z11 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := z60+z67
  have hz68 : RationalBound (-14158751629975780614768802563767589/50000000000000000000000000000000000) (-7079375814905913008337649889558389/25000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_add hz60 hz67 (by norm_num) (by norm_num)
  let z69 : ℝ := besselPartial z9 z11 7
  have hz69 : RationalBound (-14158751629975780614768802563767589/50000000000000000000000000000000000) (-7079375814905913008337649889558389/25000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz68 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68]) <;> ring_nf
  let z70 : ℝ := 7
  have hz70 : RationalBound 7 7 z70 := by
    dsimp only [z70]
    constructor <;> norm_num
  let z71 : ℝ := z9+z61
  have hz71 : RationalBound (551339312526814944773879917860686033/100000000000000000000000000000000000) (275669656263407472386939958930343017/50000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_add hz9 hz61 (by norm_num) (by norm_num)
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (3859375187687704613417159425024802231/100000000000000000000000000000000000) (1929687593843852306708579712512401119/50000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z67*z11
  have hz73 : RationalBound (-1584937056201/100000000000000000000000000000000000) (-792468528091/50000000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz67 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := 1/z72
  have hz74 : RationalBound (2591092991399826138754068580402753/100000000000000000000000000000000000) (1295546495699913069377034290201377/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_inv_pos hz72 (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := z73*z74
  have hz75 : RationalBound (-20533596491/50000000000000000000000000000000000) (-2053359649/5000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_mul hz73 hz74
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := real0F1Term z9 z11 7
  have hz76 : RationalBound (-20533596491/50000000000000000000000000000000000) (-2053359649/5000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z9 z11 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := z69+z76
  have hz77 : RationalBound (-176984395374697257684610288717051/625000000000000000000000000000000) (-3539687907452956504168830078178317/12500000000000000000000000000000000) z77 := by
    dsimp only [z77]
    exact rationalBound_add hz69 hz76 (by norm_num) (by norm_num)
  let z78 : ℝ := besselPartial z9 z11 8
  have hz78 : RationalBound (-176984395374697257684610288717051/625000000000000000000000000000000) (-3539687907452956504168830078178317/12500000000000000000000000000000000) z78 := by
    dsimp only [z78]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz77 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77]) <;> ring_nf
  let z79 : ℝ := 8
  have hz79 : RationalBound 8 8 z79 := by
    dsimp only [z79]
    constructor <;> norm_num
  let z80 : ℝ := z9+z70
  have hz80 : RationalBound (651339312526814944773879917860686033/100000000000000000000000000000000000) (325669656263407472386939958930343017/50000000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_add hz9 hz70 (by norm_num) (by norm_num)
  let z81 : ℝ := z79*z80
  have hz81 : RationalBound (651339312526814944773879917860686033/12500000000000000000000000000000000) (325669656263407472386939958930343017/6250000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz79 hz80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z76*z11
  have hz82 : RationalBound (51333991/50000000000000000000000000000000000) (102667983/100000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz76 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := 1/z81
  have hz83 : RationalBound (479780651942661158372167868050713/25000000000000000000000000000000000) (1919122607770644633488671472202853/100000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_inv_pos hz81 (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z82*z83
  have hz84 : RationalBound (492581/25000000000000000000000000000000000) (78813/4000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz82 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := real0F1Term z9 z11 8
  have hz85 : RationalBound (492581/25000000000000000000000000000000000) (78813/4000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z9 z11 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84]) <;> ring_nf
  let z86 : ℝ := real0F1 z9 z11
  have hz86 : RationalBound (-2831750325995156122953764619866881/10000000000000000000000000000000000) (-14158751629811826016675320310742943/50000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_of_error (e := (78813/2000000000000000000000000000000000)) hz78 (by
      have h := real0F1_truncation (a := z9) (x := z11)
        (by linarith only [hz9.1]) (by norm_num [z11]) (N := 8) (by norm_num)
      have ht : |z85| ≤ (78813/4000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz85.1,hz85.2]
      change |real0F1 z9 z11-z78| ≤ 2*|z85| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z87 : ℝ := -z6
  have hz87 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_neg hz6 (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z3
  have hz88 : RationalBound (111336904818035993495052079040804251/25000000000000000000000000000000000) (445347619272143973980208937460327459/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (111336904818035993495052079040804251/50000000000000000000000000000000000) (22267380963607198699010446873016373/10000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := z89/2
  have hz90 : RationalBound (111336904818035993495052079040804251/100000000000000000000000000000000000) (22267380963607198699010446873016373/20000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    constructor <;> linarith only [hz89.1,hz89.2]
  let z91 : ℝ := z90/2
  have hz91 : RationalBound (445347619272143973980208316163217/800000000000000000000000000000000) (55668452409017996747526117182540933/100000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    constructor <;> linarith only [hz90.1,hz90.2]
  let z92 : ℝ := Real.exp z91
  have hz92 : RationalBound (21810972489993239926303730576625491/12500000000000000000000000000000000) (1744877799199459194112992101817291/1000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_exp hz91 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z93 : ℝ := z92*z92
  have hz93 : RationalBound (304459853413914824023782806835774221/100000000000000000000000000000000000) (304459853413914824026816680196288151/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_mul hz92 hz92
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z94 : ℝ := Real.exp z90
  have hz94 : RationalBound (304459853413914824023782806835774221/100000000000000000000000000000000000) (304459853413914824026816680196288151/100000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    rw [exp_eq_half_square]
    exact hz93
  let z95 : ℝ := z94*z94
  have hz95 : RationalBound (37078320936329000849971618117173407/4000000000000000000000000000000000) (463479011704112510633882152850852111/50000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz94 hz94
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := Real.exp z89
  have hz96 : RationalBound (37078320936329000849971618117173407/4000000000000000000000000000000000) (463479011704112510633882152850852111/50000000000000000000000000000000000) z96 := by
    dsimp only [z96]
    rw [exp_eq_half_square]
    exact hz95
  let z97 : ℝ := z96*z96
  have hz97 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_mul hz96 hz96
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z98 : ℝ := Real.exp z88
  have hz98 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z98 := by
    dsimp only [z98]
    rw [exp_eq_half_square]
    exact hz97
  let z99 : ℝ := (1/20 : ℝ)^z6
  have hz99 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    rw [one_twentieth_rpow]
    convert hz98 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98]) <;> ring_nf
  let z100 : ℝ := z99*z86
  have hz100 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_mul hz99 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z101 : ℝ := qsiBesselJ z6 (1/10)
  have hz101 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z101 := by
    dsimp only [z101]
    unfold qsiBesselJ
    norm_num only
    convert hz100 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100]) <;> ring_nf
  exact hz101

end Mukanov
