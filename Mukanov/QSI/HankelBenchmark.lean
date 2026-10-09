import Mukanov.QSI.HankelBesselNu
import Mukanov.QSI.HankelBesselNuMinusOne
import Mukanov.QSI.HankelBesselNegNu
import Mukanov.QSI.HankelBesselOneMinusNu

namespace Mukanov

set_option maxHeartbeats 1800000 in
/-- Exact canonical Hankel input at the manuscript benchmark. These are
proved interval memberships, not assumptions on arbitrary shell amplitudes. -/
theorem qsiHankel_actual_benchmark_intervals :
    RationalBound (46579622/100000) (46579623/100000) (qsiHankelS (qsiHankelOrder (1/5)) (1/10)) ∧
    RationalBound (-10956191/1000000) (-10956190/1000000) (qsiHankelQ (qsiHankelOrder (1/5)) (1/10)) ∧
    Real.sin (Real.pi*qsiHankelOrder (1/5)) ≠ 0 := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.pi
  have hz1 : RationalBound (157079632679489661923/50000000000000000000) (314159265358979323847/100000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiHankelBenchmark_constants.2.1
  let z2 : ℝ := 1
  have hz2 : RationalBound 1 1 z2 := by
    dsimp only [z2]
    constructor <;> norm_num
  let z3 : ℝ := -z2
  have hz3 : RationalBound (-1) (-1) z3 := by
    dsimp only [z3]
    exact rationalBound_neg hz2 (by norm_num) (by norm_num)
  let z4 : ℝ := z0+z3
  have hz4 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_add hz0 hz3 (by norm_num) (by norm_num)
  let z5 : ℝ := -z0
  have hz5 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z6 : ℝ := -z0
  have hz6 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z7 : ℝ := z2+z6
  have hz7 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz2 hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := qsiBesselJ z0 (1/10)
  have hz8 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact qsiBesselNu_bound
  let z9 : ℝ := qsiBesselJ z4 (1/10)
  have hz9 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact qsiBesselNuMinusOne_bound
  let z10 : ℝ := qsiBesselJ z5 (1/10)
  have hz10 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact qsiBesselNegNu_bound
  let z11 : ℝ := qsiBesselJ z7 (1/10)
  have hz11 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact qsiBesselOneMinusNu_bound
  let z12 : ℝ := (3/2)
  have hz12 : RationalBound (3/2) (3/2) z12 := by
    dsimp only [z12]
    constructor <;> norm_num
  let z13 : ℝ := -z12
  have hz13 : RationalBound (-3/2) (-3/2) z13 := by
    dsimp only [z13]
    exact rationalBound_neg hz12 (by norm_num) (by norm_num)
  let z14 : ℝ := z0+z13
  have hz14 : RationalBound (-669656263407472386939958930343017/50000000000000000000000000000000000) (-1339312526814944773879917860686033/100000000000000000000000000000000000) z14 := by
    dsimp only [z14]
    exact rationalBound_add hz0 hz13 (by norm_num) (by norm_num)
  let z15 : ℝ := z1*z14
  have hz15 : RationalBound (-4207574395102613464735521247955561/100000000000000000000000000000000000) (-4207574395102613464722128122687407/100000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz1 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := Real.pi*(z0-3/2)
  have hz16 : RationalBound (-4207574395102613464735521247955561/100000000000000000000000000000000000) (-4207574395102613464722128122687407/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    convert hz15 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15]) <;> ring_nf
  let z17 : ℝ := z16*z16
  have hz17 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := 2
  have hz18 : RationalBound 2 2 z18 := by
    dsimp only [z18]
    constructor <;> norm_num
  let z19 : ℝ := 1/z18
  have hz19 : RationalBound (1/2) (1/2) z19 := by
    dsimp only [z19]
    exact rationalBound_inv_pos hz18 (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z17*z19
  have hz20 : RationalBound (17703682290323123598504653681/20000000000000000000000000000000) (11064801431451952249135849264311/12500000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz17 hz19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := -z20
  have hz21 : RationalBound (-11064801431451952249135849264311/12500000000000000000000000000000000) (-17703682290323123598504653681/20000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_neg hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := z2+z21
  have hz22 : RationalBound (12488935198568548047750864150735689/12500000000000000000000000000000000) (19982296317709676876401495346319/20000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_add hz2 hz21 (by norm_num) (by norm_num)
  let z23 : ℝ := z16*z16
  have hz23 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z24 : ℝ := z23*z23
  have hz24 : RationalBound (313420366636700599156760224569/100000000000000000000000000000000000) (313420366636700599160750816619/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_mul hz23 hz23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z25 : ℝ := 24
  have hz25 : RationalBound 24 24 z25 := by
    dsimp only [z25]
    constructor <;> norm_num
  let z26 : ℝ := 1/z25
  have hz26 : RationalBound (2083333333333333333333333333333333/50000000000000000000000000000000000) (4166666666666666666666666666666667/100000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_inv_pos hz25 (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := z24*z26
  have hz27 : RationalBound (1305918194319585829819834269/10000000000000000000000000000000000) (163239774289948228729557717/1250000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz24 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z22+z27
  have hz28 : RationalBound (49955747323865163788932605702114101/50000000000000000000000000000000000) (2497787366193258189446644377405309/2500000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_add hz22 hz27 (by norm_num) (by norm_num)
  let z29 : ℝ := z16*z16
  have hz29 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z29*z16
  have hz30 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz29 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := z30*z30
  have hz31 : RationalBound (554869459425273677803622351/100000000000000000000000000000000000) (554869459425273677814219579/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    exact rationalBound_mul hz30 hz30
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z32 : ℝ := 720
  have hz32 : RationalBound 720 720 z32 := by
    dsimp only [z32]
    constructor <;> norm_num
  let z33 : ℝ := 1/z32
  have hz33 : RationalBound (17361111111111111111111111111111/12500000000000000000000000000000000) (138888888888888888888888888888889/100000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    exact rationalBound_inv_pos hz32 (by norm_num) (by norm_num) (by norm_num)
  let z34 : ℝ := z31*z33
  have hz34 : RationalBound (770652026979546774727253/100000000000000000000000000000000000) (192663006744886693685493/25000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz31 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := -z34
  have hz35 : RationalBound (-192663006744886693685493/25000000000000000000000000000000000) (-770652026979546774727253/100000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_neg hz34 (by norm_num) (by norm_num)
  let z36 : ℝ := z28+z35
  have hz36 : RationalBound (9991149464695967555088566462948623/10000000000000000000000000000000000) (99911494646959675550886228321485107/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_add hz28 hz35 (by norm_num) (by norm_num)
  let z37 : ℝ := z16*z16
  have hz37 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := z37*z16
  have hz38 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_mul hz37 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := 6
  have hz39 : RationalBound 6 6 z39 := by
    dsimp only [z39]
    constructor <;> norm_num
  let z40 : ℝ := 1/z39
  have hz40 : RationalBound (8333333333333333333333333333333333/50000000000000000000000000000000000) (16666666666666666666666666666666667/100000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    exact rationalBound_inv_pos hz39 (by norm_num) (by norm_num) (by norm_num)
  let z41 : ℝ := z38*z40
  have hz41 : RationalBound (-620746335864959727569580002243/50000000000000000000000000000000000) (-1241492671729919455127304622753/100000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_mul hz38 hz40
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z42 : ℝ := -z41
  have hz42 : RationalBound (1241492671729919455127304622753/100000000000000000000000000000000000) (620746335864959727569580002243/50000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_neg hz41 (by norm_num) (by norm_num)
  let z43 : ℝ := z16+z42
  have hz43 : RationalBound (-525791612803860443160049242916601/12500000000000000000000000000000000) (-4206332902430883545266988962682921/100000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_add hz16 hz42 (by norm_num) (by norm_num)
  let z44 : ℝ := z16*z16
  have hz44 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := z44*z44
  have hz45 : RationalBound (313420366636700599156760224569/100000000000000000000000000000000000) (313420366636700599160750816619/100000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz44 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z45*z16
  have hz46 : RationalBound (-6593697547821274290246014211/50000000000000000000000000000000000) (-1318739509564254858028214451/10000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz45 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 120
  have hz47 : RationalBound 120 120 z47 := by
    dsimp only [z47]
    constructor <;> norm_num
  let z48 : ℝ := 1/z47
  have hz48 : RationalBound (833333333333333333333333333333333/100000000000000000000000000000000000) (416666666666666666666666666666667/50000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_inv_pos hz47 (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := z46*z48
  have hz49 : RationalBound (-109894959130354571504100237/100000000000000000000000000000000000) (-27473739782588642875587801/25000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_mul hz46 hz48
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z50 : ℝ := z43+z49
  have hz50 : RationalBound (-841266602465168535126993089486609/20000000000000000000000000000000000) (-33650664098606741404972483720273/800000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz43 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := z16*z16
  have hz51 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z52 : ℝ := z51*z16
  have hz52 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_mul hz51 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z53 : ℝ := z52*z52
  have hz53 : RationalBound (554869459425273677803622351/100000000000000000000000000000000000) (554869459425273677814219579/100000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz52 hz52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := z53*z16
  have hz54 : RationalBound (-2334654530102210020346143/10000000000000000000000000000000000) (-5836636325255525050735307/25000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz53 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := 5040
  have hz55 : RationalBound 5040 5040 z55 := by
    dsimp only [z55]
    constructor <;> norm_num
  let z56 : ℝ := 1/z55
  have hz56 : RationalBound (19841269841269841269841269841269/100000000000000000000000000000000000) (1984126984126984126984126984127/10000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz55 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z54*z56
  have hz57 : RationalBound (-4632251051790099246719/100000000000000000000000000000000000) (-926450210358019849323/20000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz54 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := -z57
  have hz58 : RationalBound (926450210358019849323/20000000000000000000000000000000000) (4632251051790099246719/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_neg hz57 (by norm_num) (by norm_num)
  let z59 : ℝ := z50+z58
  have hz59 : RationalBound (-420633301232121042458317534818643/10000000000000000000000000000000000) (-2103166506160605212284885182893703/50000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz50 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := trigCos7 z16
  have hz60 : RationalBound (9991149464695967555088566462948623/10000000000000000000000000000000000) (99911494646959675550886228321485107/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    unfold trigCos7
    convert hz36 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := trigSin7 z16
  have hz61 : RationalBound (-420633301232121042458317534818643/10000000000000000000000000000000000) (-2103166506160605212284885182893703/50000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    unfold trigSin7
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60]) <;> ring_nf
  let z62 : ℝ := Real.cos z16
  have hz62 : RationalBound (49955747323479813412266685815778321/50000000000000000000000000000000000) (19982298929391944855447704263882939/20000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_of_error (e := (98232326222683826048151280530708859921514052503141861146887674846313520699226590120078708844731703366531798459085366322353322030635004377885437601737728222980619584463235173712081558122068829527163112848978922552952806532383091134688091459536893314822914369561720521281/201600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) hz60 (by have h := trigTaylor7_error_of_le (x := z16) (r := (4207574395102613464735521247955561/100000000000000000000000000000000000)) (by apply abs_le.mpr; constructor <;> linarith only [hz16.1,hz16.2]) (by norm_num); convert h.1 using 1 <;> norm_num [Nat.factorial]) (by norm_num) (by norm_num)
  let z63 : ℝ := Real.sin z16
  have hz63 : RationalBound (-2103166506160629575467734173058009/50000000000000000000000000000000000) (-2103166506160580849108738683928909/50000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_of_error (e := (98232326222683826048151280530708859921514052503141861146887674846313520699226590120078708844731703366531798459085366322353322030635004377885437601737728222980619584463235173712081558122068829527163112848978922552952806532383091134688091459536893314822914369561720521281/201600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) hz61 (by have h := trigTaylor7_error_of_le (x := z16) (r := (4207574395102613464735521247955561/100000000000000000000000000000000000)) (by apply abs_le.mpr; constructor <;> linarith only [hz16.1,hz16.2]) (by norm_num); convert h.2 using 1 <;> norm_num [Nat.factorial]) (by norm_num) (by norm_num)
  let z64 : ℝ := Real.cos (Real.pi*z0)
  have hz64 : RationalBound (-2103166506160629575467734173058009/50000000000000000000000000000000000) (-2103166506160580849108738683928909/50000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    rw [cos_order_shift]
    convert hz63 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63]) <;> ring_nf
  let z65 : ℝ := -z62
  have hz65 : RationalBound (-19982298929391944855447704263882939/20000000000000000000000000000000000) (-49955747323479813412266685815778321/50000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_neg hz62 (by norm_num) (by norm_num)
  let z66 : ℝ := Real.sin (Real.pi*z0)
  have hz66 : RationalBound (-19982298929391944855447704263882939/20000000000000000000000000000000000) (-49955747323479813412266685815778321/50000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    rw [sin_order_shift]
    convert hz65 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65]) <;> ring_nf
  let z67 : ℝ := z64*z8
  have hz67 : RationalBound (-9283707333807223604705336841227/25000000000000000000000000000000000) (-18567414667193982056560804839377/50000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    exact rationalBound_mul hz64 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z68 : ℝ := -z10
  have hz68 : RationalBound (1216592400504438855283106355295736843/50000000000000000000000000000000000) (152074050064815834184109600630892133/6250000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_neg hz10 (by norm_num) (by norm_num)
  let z69 : ℝ := z67+z68
  have hz69 : RationalBound (1216573833089771240835896944622054389/50000000000000000000000000000000000) (1216573833103859479490820244242297687/50000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_add hz67 hz68 (by norm_num) (by norm_num)
  let z70 : ℝ := 1/z66
  have hz70 : RationalBound (-100088583754404945689773421455862921/100000000000000000000000000000000000) (-12511072969300606008042158731768181/12500000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_inv_neg hz66 (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := z69*z70
  have hz71 : RationalBound (-304412879970082759059175862451623653/12500000000000000000000000000000000) (-2435303039732458260011078860316316739/100000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz69 hz70
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := qsiBesselYNoninteger z0 (1/10)
  have hz72 : RationalBound (-304412879970082759059175862451623653/12500000000000000000000000000000000) (-2435303039732458260011078860316316739/100000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    unfold qsiBesselYNoninteger
    convert hz71 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71]) <;> ring_nf
  let z73 : ℝ := z64*z9
  have hz73 : RationalBound (-1103350939395050070008873364011029/100000000000000000000000000000000000) (-137918867421253817483330191204729/12500000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz64 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z73+z11
  have hz74 : RationalBound (7700844481016590191912070580828093/3125000000000000000000000000000000) (123213511697725111124832327033794933/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_add hz73 hz11 (by norm_num) (by norm_num)
  let z75 : ℝ := 1/z66
  have hz75 : RationalBound (-100088583754404945689773421455862921/100000000000000000000000000000000000) (-12511072969300606008042158731768181/12500000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_inv_neg hz66 (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := z74*z75
  have hz76 : RationalBound (-246645317704642265931411566839699739/100000000000000000000000000000000000) (-123322658850860051594974099795001319/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_mul hz74 hz75
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z77 : ℝ := qsiBesselYNoninteger (z0-1) (1/10)
  have hz77 : RationalBound (-246645317704642265931411566839699739/100000000000000000000000000000000000) (-123322658850860051594974099795001319/50000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    unfold qsiBesselYNoninteger
    rw [mul_sub,mul_one,Real.sin_sub_pi,Real.cos_sub_pi,show -(z0-1)=1-z0 by ring]
    simp only [div_neg,neg_sub,neg_add_rev]
    convert hz76 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76]) <;> ring_nf
  let z78 : ℝ := 4
  have hz78 : RationalBound 4 4 z78 := by
    dsimp only [z78]
    constructor <;> norm_num
  let z79 : ℝ := 1/z78
  have hz79 : RationalBound (1/4) (1/4) z79 := by
    dsimp only [z79]
    exact rationalBound_inv_pos hz78 (by norm_num) (by norm_num) (by norm_num)
  let z80 : ℝ := z1*z79
  have hz80 : RationalBound (157079632679489661923/200000000000000000000) (314159265358979323847/400000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz1 hz79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z8*z8
  have hz81 : RationalBound (3896956553785975743049040538373/50000000000000000000000000000000000) (1948478276981145436933451288273/25000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz8 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z72*z72
  have hz82 : RationalBound (5930700895330151174627760147052422517/10000000000000000000000000000000000) (926672014916800130479946707362765577/1562500000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz72 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := z81+z82
  have hz83 : RationalBound (14826754186803654829557271892151325479/25000000000000000000000000000000000) (2965350837429415813764916850251107501/5000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_add hz81 hz82 (by norm_num) (by norm_num)
  let z84 : ℝ := z80*z83
  have hz84 : RationalBound (23289811014922035466885191998597307603/50000000000000000000000000000000000) (23289811015461485000532751721863553107/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz80 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := -z1
  have hz85 : RationalBound (-314159265358979323847/100000000000000000000) (-157079632679489661923/50000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_neg hz1 (by norm_num) (by norm_num)
  let z86 : ℝ := 1/z78
  have hz86 : RationalBound (1/4) (1/4) z86 := by
    dsimp only [z86]
    exact rationalBound_inv_pos hz78 (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z85*z86
  have hz87 : RationalBound (-314159265358979323847/400000000000000000000) (-157079632679489661923/200000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz85 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z8*z9
  have hz88 : RationalBound (115786466542941464989979799316717/50000000000000000000000000000000000) (4631458661927347607958079806327/2000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz8 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z72*z77
  have hz89 : RationalBound (3003280459673884315347780497630664037/50000000000000000000000000000000000) (240262436779539821264675127786100139/4000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_mul hz72 hz77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z90 : ℝ := z88+z89
  have hz90 : RationalBound (1501698123070213628406385238714990377/25000000000000000000000000000000000) (240271699696863675959891043945712793/4000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    exact rationalBound_add hz88 hz89 (by norm_num) (by norm_num)
  let z91 : ℝ := (1/10)
  have hz91 : RationalBound (1/10) (1/10) z91 := by
    dsimp only [z91]
    constructor <;> norm_num
  let z92 : ℝ := z91*z90
  have hz92 : RationalBound (12013584984561709027251081909719923/2000000000000000000000000000000000) (600679249242159189899727609864281983/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz90
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := -z0
  have hz93 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z94 : ℝ := z12+z93
  have hz94 : RationalBound (1339312526814944773879917860686033/100000000000000000000000000000000000) (669656263407472386939958930343017/50000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_add hz12 hz93 (by norm_num) (by norm_num)
  let z95 : ℝ := z8*z8
  have hz95 : RationalBound (3896956553785975743049040538373/50000000000000000000000000000000000) (1948478276981145436933451288273/25000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz8 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := z72*z72
  have hz96 : RationalBound (5930700895330151174627760147052422517/10000000000000000000000000000000000) (926672014916800130479946707362765577/1562500000000000000000000000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz72 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := z95+z96
  have hz97 : RationalBound (14826754186803654829557271892151325479/25000000000000000000000000000000000) (2965350837429415813764916850251107501/5000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_add hz95 hz96 (by norm_num) (by norm_num)
  let z98 : ℝ := z94*z97
  have hz98 : RationalBound (794306304575682586157771167406394031/100000000000000000000000000000000000) (12411036009282510649754302174423331/1562500000000000000000000000000000) z98 := by
    dsimp only [z98]
    exact rationalBound_mul hz94 hz97
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z99 : ℝ := z92+z98
  have hz99 : RationalBound (1394985553803768037520325262892390181/100000000000000000000000000000000000) (1394985553836239871484002949027375167/100000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    exact rationalBound_add hz92 hz98 (by norm_num) (by norm_num)
  let z100 : ℝ := z87*z99
  have hz100 : RationalBound (-1095619091948955048203937579386255507/100000000000000000000000000000000000) (-547809545961725864721615388284097243/50000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_mul hz87 hz99
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z101 : ℝ := qsiHankelS z0 (1/10)
  have hz101 : RationalBound (23289811014922035466885191998597307603/50000000000000000000000000000000000) (23289811015461485000532751721863553107/50000000000000000000000000000000000) z101 := by
    dsimp only [z101]
    unfold qsiHankelS
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100]) <;> ring_nf
  let z102 : ℝ := qsiHankelQ z0 (1/10)
  have hz102 : RationalBound (-1095619091948955048203937579386255507/100000000000000000000000000000000000) (-547809545961725864721615388284097243/50000000000000000000000000000000000) z102 := by
    dsimp only [z102]
    unfold qsiHankelQ
    convert hz100 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101]) <;> ring_nf
  refine ⟨rationalBound_widen hz101 (by norm_num) (by norm_num),
    rationalBound_widen hz102 (by norm_num) (by norm_num),?_⟩
  have hneg : z66 < 0 := by linarith only [hz66.2]
  exact ne_of_lt hneg

end Mukanov
