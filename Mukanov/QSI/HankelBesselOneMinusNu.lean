import Mukanov.QSI.HankelGammaNu
import Mukanov.QSI.HankelGammaTwoMinusNu

namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselOneMinusNu_bound : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000)
    (qsiBesselJ (1-qsiHankelOrder (1/5)) (1/10)) := by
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
  let z7 : ℝ := -z0
  have hz7 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z8 : ℝ := z6+z7
  have hz8 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_add hz6 hz7 (by norm_num) (by norm_num)
  let z9 : ℝ := 2
  have hz9 : RationalBound 2 2 z9 := by
    dsimp only [z9]
    constructor <;> norm_num
  let z10 : ℝ := -z0
  have hz10 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z11 : ℝ := z9+z10
  have hz11 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact rationalBound_add hz9 hz10 (by norm_num) (by norm_num)
  let z12 : ℝ := (-1/400)
  have hz12 : RationalBound (-1/400) (-1/400) z12 := by
    dsimp only [z12]
    constructor <;> norm_num
  let z13 : ℝ := real0F1Term z11 z12 0
  have hz13 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z13 := by
    dsimp only [z13]
    rw [real0F1Term_zero]
    convert hz5 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12]) <;> ring_nf
  let z14 : ℝ := besselPartial z11 z12 0
  have hz14 : RationalBound 0 0 z14 := by
    dsimp only [z14]
    simp [RationalBound]
  let z15 : ℝ := z14+z13
  have hz15 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_add hz14 hz13 (by norm_num) (by norm_num)
  let z16 : ℝ := besselPartial z11 z12 1
  have hz16 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z16 := by
    dsimp only [z16]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz15 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15]) <;> ring_nf
  let z17 : ℝ := 0
  have hz17 : RationalBound 0 0 z17 := by
    dsimp only [z17]
    constructor <;> norm_num
  let z18 : ℝ := z11+z17
  have hz18 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_add hz11 hz17 (by norm_num) (by norm_num)
  let z19 : ℝ := z6*z18
  have hz19 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz6 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z13*z12
  have hz20 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz13 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := 1/z19
  have hz21 : RationalBound (194782506968259807388893900636488247/100000000000000000000000000000000000) (48695626742064951847223475159122063/25000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_inv_pos hz19 (by norm_num) (by norm_num) (by norm_num)
  let z22 : ℝ := z20*z21
  have hz22 : RationalBound (-2202604813937105217704002978871/781250000000000000000000000000000) (-281933416180684834751841761768089/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_mul hz20 hz21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z23 : ℝ := real0F1Term z11 z12 1
  have hz23 : RationalBound (-2202604813937105217704002978871/781250000000000000000000000000000) (-281933416180684834751841761768089/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z11 z12 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz22 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22]) <;> ring_nf
  let z24 : ℝ := z16+z23
  have hz24 : RationalBound (11523027528805421450532402195399649/20000000000000000000000000000000000) (57615137644700787964731995605132591/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_add hz16 hz23 (by norm_num) (by norm_num)
  let z25 : ℝ := besselPartial z11 z12 2
  have hz25 : RationalBound (11523027528805421450532402195399649/20000000000000000000000000000000000) (57615137644700787964731995605132591/100000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz24 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24]) <;> ring_nf
  let z26 : ℝ := z11+z6
  have hz26 : RationalBound (151339312526814944773879917860686033/100000000000000000000000000000000000) (75669656263407472386939958930343017/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_add hz11 hz6 (by norm_num) (by norm_num)
  let z27 : ℝ := z9*z26
  have hz27 : RationalBound (151339312526814944773879917860686033/50000000000000000000000000000000000) (75669656263407472386939958930343017/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz9 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z23*z12
  have hz28 : RationalBound (35241677022585604343980220221/5000000000000000000000000000000000) (704833540459873669665280953239/100000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz23 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := 1/z27
  have hz29 : RationalBound (33038342229247794935649490584632839/100000000000000000000000000000000000) (33038342229247794935649490584632841/100000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_inv_pos hz27 (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z28*z29
  have hz30 : RationalBound (29108164655120041696379982061/12500000000000000000000000000000000) (232865317243656785223095050269/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz28 hz29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := real0F1Term z11 z12 2
  have hz31 : RationalBound (29108164655120041696379982061/12500000000000000000000000000000000) (232865317243656785223095050269/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z11 z12 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := z25+z31
  have hz32 : RationalBound (57615370509344348212995582016854733/100000000000000000000000000000000000) (2880768525500901581075860935009143/5000000000000000000000000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz25 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := besselPartial z11 z12 3
  have hz33 : RationalBound (57615370509344348212995582016854733/100000000000000000000000000000000000) (2880768525500901581075860935009143/5000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz32 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32]) <;> ring_nf
  let z34 : ℝ := 3
  have hz34 : RationalBound 3 3 z34 := by
    dsimp only [z34]
    constructor <;> norm_num
  let z35 : ℝ := z11+z9
  have hz35 : RationalBound (251339312526814944773879917860686033/100000000000000000000000000000000000) (125669656263407472386939958930343017/50000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_add hz11 hz9 (by norm_num) (by norm_num)
  let z36 : ℝ := z34*z35
  have hz36 : RationalBound (754017937580444834321639753582058099/100000000000000000000000000000000000) (377008968790222417160819876791029051/50000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz34 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z31*z12
  have hz37 : RationalBound (-291081646554570981528868813/50000000000000000000000000000000000) (-582163293102400833927599641/100000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz31 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := 1/z36
  have hz38 : RationalBound (53049135844639599248355821333267/400000000000000000000000000000000) (13262283961159899812088955333316751/100000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_inv_pos hz36 (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := z37*z38
  have hz39 : RationalBound (-3088325961990961232122371/4000000000000000000000000000000000) (-38604074524440001557815953/50000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz37 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := real0F1Term z11 z12 3
  have hz40 : RationalBound (-3088325961990961232122371/4000000000000000000000000000000000) (-38604074524440001557815953/50000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z11 z12 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := z33+z40
  have hz41 : RationalBound (28807685216068099581610775606897729/50000000000000000000000000000000000) (28807685216404941286318607792275477/50000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz33 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := besselPartial z11 z12 4
  have hz42 : RationalBound (28807685216068099581610775606897729/50000000000000000000000000000000000) (28807685216404941286318607792275477/50000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz41 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41]) <;> ring_nf
  let z43 : ℝ := 4
  have hz43 : RationalBound 4 4 z43 := by
    dsimp only [z43]
    constructor <;> norm_num
  let z44 : ℝ := z11+z34
  have hz44 : RationalBound (351339312526814944773879917860686033/100000000000000000000000000000000000) (175669656263407472386939958930343017/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_add hz11 hz34 (by norm_num) (by norm_num)
  let z45 : ℝ := z43*z44
  have hz45 : RationalBound (351339312526814944773879917860686033/25000000000000000000000000000000000) (175669656263407472386939958930343017/12500000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz43 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z40*z12
  have hz46 : RationalBound (193020372622200007789079/100000000000000000000000000000000000) (193020372624435077007649/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz40 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 1/z45
  have hz47 : RationalBound (3557814213872230447707986409276623/50000000000000000000000000000000000) (7115628427744460895415972818553247/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_inv_pos hz45 (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z46*z47
  have hz48 : RationalBound (6867306252821775130697/50000000000000000000000000000000000) (13734612505802589482091/100000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz46 hz47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := real0F1Term z11 z12 4
  have hz49 : RationalBound (6867306252821775130697/50000000000000000000000000000000000) (13734612505802589482091/100000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z11 z12 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := z42+z49
  have hz50 : RationalBound (14403842608037483443931798691014213/25000000000000000000000000000000000) (11523074086564723437028603634806609/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz42 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := besselPartial z11 z12 5
  have hz51 : RationalBound (14403842608037483443931798691014213/25000000000000000000000000000000000) (11523074086564723437028603634806609/20000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz50 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50]) <;> ring_nf
  let z52 : ℝ := 5
  have hz52 : RationalBound 5 5 z52 := by
    dsimp only [z52]
    constructor <;> norm_num
  let z53 : ℝ := z11+z43
  have hz53 : RationalBound (451339312526814944773879917860686033/100000000000000000000000000000000000) (225669656263407472386939958930343017/50000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_add hz11 hz43 (by norm_num) (by norm_num)
  let z54 : ℝ := z52*z53
  have hz54 : RationalBound (451339312526814944773879917860686033/20000000000000000000000000000000000) (225669656263407472386939958930343017/10000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz52 hz53
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z49*z12
  have hz55 : RationalBound (-17168265632253236853/50000000000000000000000000000000000) (-34336531264108875653/100000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz49 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := 1/z54
  have hz56 : RationalBound (27695349492201282007477067258779/625000000000000000000000000000000) (4431255918752205121196330761404641/100000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz54 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z55*z56
  have hz57 : RationalBound (-1521539573952644497/100000000000000000000000000000000000) (-380384893483756477/25000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz55 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := real0F1Term z11 z12 5
  have hz58 : RationalBound (-1521539573952644497/100000000000000000000000000000000000) (-380384893483756477/25000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z11 z12 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := z51+z58
  have hz59 : RationalBound (11523074086429986450837524162282471/20000000000000000000000000000000000) (57615370432823615663603444239007137/100000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz51 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := besselPartial z11 z12 6
  have hz60 : RationalBound (11523074086429986450837524162282471/20000000000000000000000000000000000) (57615370432823615663603444239007137/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := 6
  have hz61 : RationalBound 6 6 z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z11+z52
  have hz62 : RationalBound (551339312526814944773879917860686033/100000000000000000000000000000000000) (275669656263407472386939958930343017/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_add hz11 hz52 (by norm_num) (by norm_num)
  let z63 : ℝ := z61*z62
  have hz63 : RationalBound (1654017937580444834321639753582058099/50000000000000000000000000000000000) (827008968790222417160819876791029051/25000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz61 hz62
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z58*z12
  have hz64 : RationalBound (950962233709391/25000000000000000000000000000000000) (950962233720403/25000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz58 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := 1/z63
  have hz65 : RationalBound (1511470911649898580939873338568273/50000000000000000000000000000000000) (3022941823299797161879746677136547/100000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z64*z65
  have hz66 : RationalBound (28747035086587/25000000000000000000000000000000000) (114988140347681/100000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz64 hz65
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := real0F1Term z11 z12 6
  have hz67 : RationalBound (28747035086587/25000000000000000000000000000000000) (114988140347681/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z11 z12 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := z60+z67
  have hz68 : RationalBound (57615370432149932254302608951758703/100000000000000000000000000000000000) (28807685216411807831859216189677409/50000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_add hz60 hz67 (by norm_num) (by norm_num)
  let z69 : ℝ := besselPartial z11 z12 7
  have hz69 : RationalBound (57615370432149932254302608951758703/100000000000000000000000000000000000) (28807685216411807831859216189677409/50000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz68 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68]) <;> ring_nf
  let z70 : ℝ := 7
  have hz70 : RationalBound 7 7 z70 := by
    dsimp only [z70]
    constructor <;> norm_num
  let z71 : ℝ := z11+z61
  have hz71 : RationalBound (651339312526814944773879917860686033/100000000000000000000000000000000000) (325669656263407472386939958930343017/50000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_add hz11 hz61 (by norm_num) (by norm_num)
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (4559375187687704613417159425024802231/100000000000000000000000000000000000) (2279687593843852306708579712512401119/50000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z67*z12
  have hz73 : RationalBound (-28747035087/10000000000000000000000000000000000) (-57494070173/20000000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz67 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := 1/z72
  have hz74 : RationalBound (438656596061861630511696336503509/20000000000000000000000000000000000) (1096641490154654076279240841258773/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_inv_pos hz72 (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := z73*z74
  have hz75 : RationalBound (-157625957/2500000000000000000000000000000000) (-3152519139/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_mul hz73 hz74
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := real0F1Term z11 z12 7
  have hz76 : RationalBound (-157625957/2500000000000000000000000000000000) (-3152519139/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z11 z12 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := z69+z76
  have hz77 : RationalBound (57615370432149932254302602646720423/100000000000000000000000000000000000) (2880768521641180783185921303715827/5000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    exact rationalBound_add hz69 hz76 (by norm_num) (by norm_num)
  let z78 : ℝ := besselPartial z11 z12 8
  have hz78 : RationalBound (57615370432149932254302602646720423/100000000000000000000000000000000000) (2880768521641180783185921303715827/5000000000000000000000000000000000) z78 := by
    dsimp only [z78]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz77 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77]) <;> ring_nf
  let z79 : ℝ := 8
  have hz79 : RationalBound 8 8 z79 := by
    dsimp only [z79]
    constructor <;> norm_num
  let z80 : ℝ := z11+z70
  have hz80 : RationalBound (751339312526814944773879917860686033/100000000000000000000000000000000000) (375669656263407472386939958930343017/50000000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_add hz11 hz70 (by norm_num) (by norm_num)
  let z81 : ℝ := z79*z80
  have hz81 : RationalBound (751339312526814944773879917860686033/12500000000000000000000000000000000) (375669656263407472386939958930343017/6250000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz79 hz80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z76*z12
  have hz82 : RationalBound (3152519/20000000000000000000000000000000000) (3940649/25000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz76 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := 1/z81
  have hz83 : RationalBound (831847860985836603016023672213569/50000000000000000000000000000000000) (1663695721971673206032047344427139/100000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_inv_pos hz81 (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z82*z83
  have hz84 : RationalBound (262241/100000000000000000000000000000000000) (131121/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz82 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := real0F1Term z11 z12 8
  have hz85 : RationalBound (262241/100000000000000000000000000000000000) (131121/50000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z11 z12 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84]) <;> ring_nf
  let z86 : ℝ := real0F1 z11 z12
  have hz86 : RationalBound (57615370432149932254302602646195939/100000000000000000000000000000000000) (900240163012868994745600407419391/1562500000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_of_error (e := (131121/25000000000000000000000000000000000)) hz78 (by
      have h := real0F1_truncation (a := z11) (x := z12)
        (by linarith only [hz11.1]) (by norm_num [z12]) (N := 8) (by norm_num)
      have ht : |z85| ≤ (131121/50000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz85.1,hz85.2]
      change |real0F1 z11 z12-z78| ≤ 2*|z85| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z87 : ℝ := -z8
  have hz87 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_neg hz8 (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z3
  have hz88 : RationalBound (5830975676669794985467438668239883/4000000000000000000000000000000000) (145774391916744874636686170073444341/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (72887195958372437318342983352998537/100000000000000000000000000000000000) (72887195958372437318343085036722171/100000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := Real.exp z89
  have hz90 : RationalBound (207274115262963243646656586940217667/100000000000000000000000000000000000) (103637057631481621878901220261082423/50000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    exact rationalBound_exp hz89 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z91 : ℝ := z90*z90
  have hz91 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_mul hz90 hz90
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z92 : ℝ := Real.exp z88
  have hz92 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    rw [exp_eq_half_square]
    exact hz91
  let z93 : ℝ := (1/20 : ℝ)^z8
  have hz93 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    rw [one_twentieth_rpow]
    convert hz92 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92]) <;> ring_nf
  let z94 : ℝ := z93*z86
  have hz94 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_mul hz93 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := qsiBesselJ z8 (1/10)
  have hz95 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    unfold qsiBesselJ
    norm_num only
    convert hz94 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94]) <;> ring_nf
  exact hz95

end Mukanov
