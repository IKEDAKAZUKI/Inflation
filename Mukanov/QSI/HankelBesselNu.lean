import Mukanov.QSI.HankelGammaNu
import Mukanov.QSI.HankelGammaTwoMinusNu

namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNu_bound : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000)
    (qsiBesselJ (qsiHankelOrder (1/5)) (1/10)) := by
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
  let z7 : ℝ := z0+z6
  have hz7 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz0 hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := z0*z1
  have hz8 : RationalBound (32923454430268763986838716612629091/25000000000000000000000000000000000) (514428975484563553762171034970021/390625000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_mul hz0 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z9 : ℝ := 1/z8
  have hz9 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_inv_pos hz8 (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := (-1/400)
  have hz10 : RationalBound (-1/400) (-1/400) z10 := by
    dsimp only [z10]
    constructor <;> norm_num
  let z11 : ℝ := real0F1Term z7 z10 0
  have hz11 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z11 := by
    dsimp only [z11]
    rw [real0F1Term_zero]
    rw [Real.Gamma_add_one (show z0 ≠ 0 by linarith only [hz0.1])]
    convert hz9 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10]) <;> ring_nf
  let z12 : ℝ := besselPartial z7 z10 0
  have hz12 : RationalBound 0 0 z12 := by
    dsimp only [z12]
    simp [RationalBound]
  let z13 : ℝ := z12+z11
  have hz13 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z13 := by
    dsimp only [z13]
    exact rationalBound_add hz12 hz11 (by norm_num) (by norm_num)
  let z14 : ℝ := besselPartial z7 z10 1
  have hz14 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z14 := by
    dsimp only [z14]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz13 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]) <;> ring_nf
  let z15 : ℝ := 0
  have hz15 : RationalBound 0 0 z15 := by
    dsimp only [z15]
    constructor <;> norm_num
  let z16 : ℝ := z7+z15
  have hz16 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    exact rationalBound_add hz7 hz15 (by norm_num) (by norm_num)
  let z17 : ℝ := z6*z16
  have hz17 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz6 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := z11*z10
  have hz18 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz11 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := 1/z17
  have hz19 : RationalBound (40215444192714921674479406726705757/100000000000000000000000000000000000) (20107722096357460837239703363352879/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_inv_pos hz17 (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z18*z19
  have hz20 : RationalBound (-76342695672112813509530355940403/100000000000000000000000000000000000) (-76342695670389246212086078982091/100000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz18 hz19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := real0F1Term z7 z10 1
  have hz21 : RationalBound (-76342695672112813509530355940403/100000000000000000000000000000000000) (-76342695670389246212086078982091/100000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z7 z10 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz20 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20]) <;> ring_nf
  let z22 : ℝ := z14+z21
  have hz22 : RationalBound (75857366060148439936144413879350521/100000000000000000000000000000000000) (75857366061864497219797032314304757/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_add hz14 hz21 (by norm_num) (by norm_num)
  let z23 : ℝ := besselPartial z7 z10 2
  have hz23 : RationalBound (75857366060148439936144413879350521/100000000000000000000000000000000000) (75857366061864497219797032314304757/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz22 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22]) <;> ring_nf
  let z24 : ℝ := 2
  have hz24 : RationalBound 2 2 z24 := by
    dsimp only [z24]
    constructor <;> norm_num
  let z25 : ℝ := z7+z6
  have hz25 : RationalBound (174330343736592527613060041069656983/50000000000000000000000000000000000) (348660687473185055226120082139313967/100000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    exact rationalBound_add hz7 hz6 (by norm_num) (by norm_num)
  let z26 : ℝ := z24*z25
  have hz26 : RationalBound (174330343736592527613060041069656983/25000000000000000000000000000000000) (348660687473185055226120082139313967/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_mul hz24 hz25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := z21*z10
  have hz27 : RationalBound (38171347835194623106043039491/20000000000000000000000000000000000) (47714184795070508443456472463/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz21 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := 1/z26
  have hz28 : RationalBound (7170295045644545359480435455403077/50000000000000000000000000000000000) (2868118018257818143792174182161231/20000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_inv_pos hz26 (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := z27*z28
  have hz29 : RationalBound (53456997318021610894568589/195312500000000000000000000000000) (13684991313722494540352050223/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_mul hz27 hz28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := real0F1Term z7 z10 2
  have hz30 : RationalBound (53456997318021610894568589/195312500000000000000000000000000) (13684991313722494540352050223/50000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z7 z10 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz29 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29]) <;> ring_nf
  let z31 : ℝ := z23+z30
  have hz31 : RationalBound (75857393430131066763209191898468089/100000000000000000000000000000000000) (75857393431847124664786113018405203/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    exact rationalBound_add hz23 hz30 (by norm_num) (by norm_num)
  let z32 : ℝ := besselPartial z7 z10 3
  have hz32 : RationalBound (75857393430131066763209191898468089/100000000000000000000000000000000000) (75857393431847124664786113018405203/100000000000000000000000000000000000) z32 := by
    dsimp only [z32]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz31 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31]) <;> ring_nf
  let z33 : ℝ := 3
  have hz33 : RationalBound 3 3 z33 := by
    dsimp only [z33]
    constructor <;> norm_num
  let z34 : ℝ := z7+z24
  have hz34 : RationalBound (224330343736592527613060041069656983/50000000000000000000000000000000000) (448660687473185055226120082139313967/100000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_add hz7 hz24 (by norm_num) (by norm_num)
  let z35 : ℝ := z33*z34
  have hz35 : RationalBound (672991031209777582839180123208970949/50000000000000000000000000000000000) (1345982062419555165678360246417941901/100000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_mul hz33 hz34
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := z30*z10
  have hz36 : RationalBound (-17106239142153118175440063/25000000000000000000000000000000000) (-68424956567067661945047793/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz30 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := 1/z35
  have hz37 : RationalBound (1857379878826889356576827661520447/25000000000000000000000000000000000) (7429519515307557426307310646081789/100000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_inv_pos hz35 (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := z36*z37
  have hz38 : RationalBound (-2541822750802892029737823/50000000000000000000000000000000000) (-2541822750745506021415561/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_mul hz36 hz37
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := real0F1Term z7 z10 3
  have hz39 : RationalBound (-2541822750802892029737823/50000000000000000000000000000000000) (-2541822750745506021415561/50000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z7 z10 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz38 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38]) <;> ring_nf
  let z40 : ℝ := z32+z39
  have hz40 : RationalBound (75857393425047421261603407838992443/100000000000000000000000000000000000) (75857393426763479163295100975574081/100000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    exact rationalBound_add hz32 hz39 (by norm_num) (by norm_num)
  let z41 : ℝ := besselPartial z7 z10 4
  have hz41 : RationalBound (75857393425047421261603407838992443/100000000000000000000000000000000000) (75857393426763479163295100975574081/100000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz40 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40]) <;> ring_nf
  let z42 : ℝ := 4
  have hz42 : RationalBound 4 4 z42 := by
    dsimp only [z42]
    constructor <;> norm_num
  let z43 : ℝ := z7+z33
  have hz43 : RationalBound (274330343736592527613060041069656983/50000000000000000000000000000000000) (548660687473185055226120082139313967/100000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_add hz7 hz33 (by norm_num) (by norm_num)
  let z44 : ℝ := z42*z43
  have hz44 : RationalBound (274330343736592527613060041069656983/12500000000000000000000000000000000) (548660687473185055226120082139313967/25000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz42 hz43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := z39*z10
  have hz45 : RationalBound (12709113753727530107077/100000000000000000000000000000000000) (1270911375401446014869/10000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz39 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := 1/z44
  have hz46 : RationalBound (4556550263357776373710658409367041/100000000000000000000000000000000000) (2278275131678888186855329204683521/50000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_inv_pos hz44 (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := z45*z46
  have hz47 : RationalBound (144774289053977787929/25000000000000000000000000000000000) (144774289057246315821/25000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_mul hz45 hz46
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := real0F1Term z7 z10 4
  have hz48 : RationalBound (144774289053977787929/25000000000000000000000000000000000) (144774289057246315821/25000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z7 z10 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz47 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47]) <;> ring_nf
  let z49 : ℝ := z41+z48
  have hz49 : RationalBound (75857393425048000358759623750144159/100000000000000000000000000000000000) (15171478685352811652090265992167473/20000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_add hz41 hz48 (by norm_num) (by norm_num)
  let z50 : ℝ := besselPartial z7 z10 5
  have hz50 : RationalBound (75857393425048000358759623750144159/100000000000000000000000000000000000) (15171478685352811652090265992167473/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz49 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49]) <;> ring_nf
  let z51 : ℝ := 5
  have hz51 : RationalBound 5 5 z51 := by
    dsimp only [z51]
    constructor <;> norm_num
  let z52 : ℝ := z7+z42
  have hz52 : RationalBound (324330343736592527613060041069656983/50000000000000000000000000000000000) (648660687473185055226120082139313967/100000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_add hz7 hz42 (by norm_num) (by norm_num)
  let z53 : ℝ := z51*z52
  have hz53 : RationalBound (324330343736592527613060041069656983/10000000000000000000000000000000000) (648660687473185055226120082139313967/20000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz51 hz52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := z48*z10
  have hz54 : RationalBound (-1447742890572463159/100000000000000000000000000000000000) (-1447742890539777879/100000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz48 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := 1/z53
  have hz55 : RationalBound (96352378380543808900252281115809/3125000000000000000000000000000000) (3083276108177401884808072995705889/100000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_inv_pos hz53 (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := z54*z55
  have hz56 : RationalBound (-8927582130571533/20000000000000000000000000000000000) (-22318955325924943/50000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_mul hz54 hz55
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := real0F1Term z7 z10 5
  have hz57 : RationalBound (-8927582130571533/20000000000000000000000000000000000) (-22318955325924943/50000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z7 z10 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz56 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56]) <;> ring_nf
  let z58 : ℝ := z50+z57
  have hz58 : RationalBound (37928696712524000157060856548643247/50000000000000000000000000000000000) (75857393426764058215813419308987479/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_add hz50 hz57 (by norm_num) (by norm_num)
  let z59 : ℝ := besselPartial z7 z10 6
  have hz59 : RationalBound (37928696712524000157060856548643247/50000000000000000000000000000000000) (75857393426764058215813419308987479/100000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz58 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58]) <;> ring_nf
  let z60 : ℝ := 6
  have hz60 : RationalBound 6 6 z60 := by
    dsimp only [z60]
    constructor <;> norm_num
  let z61 : ℝ := z7+z51
  have hz61 : RationalBound (374330343736592527613060041069656983/50000000000000000000000000000000000) (748660687473185055226120082139313967/100000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    exact rationalBound_add hz7 hz51 (by norm_num) (by norm_num)
  let z62 : ℝ := z60*z61
  have hz62 : RationalBound (1122991031209777582839180123208970949/25000000000000000000000000000000000) (2245982062419555165678360246417941901/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz60 hz61
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := z57*z10
  have hz63 : RationalBound (13949347078703/12500000000000000000000000000000000) (22318955326429/20000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz57 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := 1/z62
  have hz64 : RationalBound (69568676711369078742151264837459/3125000000000000000000000000000000) (2226197654763810519748840474798689/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_inv_pos hz62 (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := z63*z64
  have hz65 : RationalBound (2484320300167/100000000000000000000000000000000000) (38817504691/1562500000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_mul hz63 hz64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := real0F1Term z7 z10 6
  have hz66 : RationalBound (2484320300167/100000000000000000000000000000000000) (38817504691/1562500000000000000000000000000000) z66 := by
    dsimp only [z66]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z7 z10 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz65 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65]) <;> ring_nf
  let z67 : ℝ := z59+z66
  have hz67 : RationalBound (75857393425048000314124197417586661/100000000000000000000000000000000000) (75857393426764058215815903629287703/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    exact rationalBound_add hz59 hz66 (by norm_num) (by norm_num)
  let z68 : ℝ := besselPartial z7 z10 7
  have hz68 : RationalBound (75857393425048000314124197417586661/100000000000000000000000000000000000) (75857393426764058215815903629287703/100000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz67 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67]) <;> ring_nf
  let z69 : ℝ := 7
  have hz69 : RationalBound 7 7 z69 := by
    dsimp only [z69]
    constructor <;> norm_num
  let z70 : ℝ := z7+z60
  have hz70 : RationalBound (424330343736592527613060041069656983/50000000000000000000000000000000000) (848660687473185055226120082139313967/100000000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_add hz7 hz60 (by norm_num) (by norm_num)
  let z71 : ℝ := z69*z70
  have hz71 : RationalBound (2970312406156147693291420287487598881/50000000000000000000000000000000000) (5940624812312295386582840574975197769/100000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz69 hz70
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := z66*z10
  have hz72 : RationalBound (-6210800751/100000000000000000000000000000000000) (-24843203/400000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz66 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := 1/z71
  have hz73 : RationalBound (1683324619200729535535309491834903/100000000000000000000000000000000000) (210415577400091191941913686479363/12500000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_inv_pos hz71 (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z72*z73
  have hz74 : RationalBound (-104547939/100000000000000000000000000000000000) (-52273969/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_mul hz72 hz73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := real0F1Term z7 z10 7
  have hz75 : RationalBound (-104547939/100000000000000000000000000000000000) (-52273969/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z7 z10 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz74 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74]) <;> ring_nf
  let z76 : ℝ := z68+z75
  have hz76 : RationalBound (37928696712524000157062098656519361/50000000000000000000000000000000000) (15171478685352811643163180704947953/20000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_add hz68 hz75 (by norm_num) (by norm_num)
  let z77 : ℝ := besselPartial z7 z10 8
  have hz77 : RationalBound (37928696712524000157062098656519361/50000000000000000000000000000000000) (15171478685352811643163180704947953/20000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz76 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76]) <;> ring_nf
  let z78 : ℝ := 8
  have hz78 : RationalBound 8 8 z78 := by
    dsimp only [z78]
    constructor <;> norm_num
  let z79 : ℝ := z7+z69
  have hz79 : RationalBound (474330343736592527613060041069656983/50000000000000000000000000000000000) (948660687473185055226120082139313967/100000000000000000000000000000000000) z79 := by
    dsimp only [z79]
    exact rationalBound_add hz7 hz69 (by norm_num) (by norm_num)
  let z80 : ℝ := z78*z79
  have hz80 : RationalBound (474330343736592527613060041069656983/6250000000000000000000000000000000) (948660687473185055226120082139313967/12500000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz78 hz79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z75*z10
  have hz81 : RationalBound (261369/100000000000000000000000000000000000) (26137/10000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz75 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := 1/z80
  have hz82 : RationalBound (1317647096064927465556481465165653/100000000000000000000000000000000000) (658823548032463732778240732582827/50000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_inv_pos hz80 (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := z81*z82
  have hz83 : RationalBound (3443/100000000000000000000000000000000000) (861/25000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_mul hz81 hz82
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := real0F1Term z7 z10 8
  have hz84 : RationalBound (3443/100000000000000000000000000000000000) (861/25000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z7 z10 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz83 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83]) <;> ring_nf
  let z85 : ℝ := real0F1 z7 z10
  have hz85 : RationalBound (37928696712524000157062098656515917/50000000000000000000000000000000000) (75857393426764058215815903524746653/100000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_of_error (e := (861/12500000000000000000000000000000000)) hz77 (by
      have h := real0F1_truncation (a := z7) (x := z10)
        (by linarith only [hz7.1]) (by norm_num [z10]) (N := 8) (by norm_num)
      have ht : |z84| ≤ (861/25000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz84.1,hz84.2]
      change |real0F1 z7 z10-z77| ≤ 2*|z84| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z86 : ℝ := -z0
  have hz86 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z87 : ℝ := z86*z3
  have hz87 : RationalBound (-445347619272143973980208937460327459/100000000000000000000000000000000000) (-111336904818035993495052079040804251/25000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz86 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z87/2
  have hz88 : RationalBound (-22267380963607198699010446873016373/10000000000000000000000000000000000) (-111336904818035993495052079040804251/50000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    constructor <;> linarith only [hz87.1,hz87.2]
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (-22267380963607198699010446873016373/20000000000000000000000000000000000) (-111336904818035993495052079040804251/100000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := z89/2
  have hz90 : RationalBound (-55668452409017996747526117182540933/100000000000000000000000000000000000) (-445347619272143973980208316163217/800000000000000000000000000000000) z90 := by
    dsimp only [z90]
    constructor <;> linarith only [hz89.1,hz89.2]
  let z91 : ℝ := Real.exp z90
  have hz91 : RationalBound (28655301834283030262994484559630631/50000000000000000000000000000000000) (28655301834283030263429121842842581/50000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_exp hz90 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z92 : ℝ := z91*z91
  have hz92 : RationalBound (32845052928554575951384272703868293/100000000000000000000000000000000000) (32845052928554575952380645706977989/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := Real.exp z89
  have hz93 : RationalBound (32845052928554575951384272703868293/100000000000000000000000000000000000) (32845052928554575952380645706977989/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    rw [exp_eq_half_square]
    exact hz92
  let z94 : ℝ := z93*z93
  have hz94 : RationalBound (2696993754698878815339830845341333/25000000000000000000000000000000000) (43151900075182061048055367447359/400000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_mul hz93 hz93
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := Real.exp z88
  have hz95 : RationalBound (2696993754698878815339830845341333/25000000000000000000000000000000000) (43151900075182061048055367447359/400000000000000000000000000000000) z95 := by
    dsimp only [z95]
    rw [exp_eq_half_square]
    exact hz94
  let z96 : ℝ := z95*z95
  have hz96 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz95 hz95
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := Real.exp z87
  have hz97 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    rw [exp_eq_half_square]
    exact hz96
  let z98 : ℝ := (1/20 : ℝ)^z0
  have hz98 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z98 := by
    dsimp only [z98]
    rw [one_twentieth_rpow]
    convert hz97 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97]) <;> ring_nf
  let z99 : ℝ := z98*z85
  have hz99 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    exact rationalBound_mul hz98 hz85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z100 : ℝ := qsiBesselJ z0 (1/10)
  have hz100 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    unfold qsiBesselJ
    norm_num only
    convert hz99 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99]) <;> ring_nf
  exact hz100

end Mukanov
