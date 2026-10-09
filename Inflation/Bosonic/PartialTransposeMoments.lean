import Inflation.Bosonic.QuadratureMomentChart

/-! Actual partial-transpose moment identities. Only an existing PT between
finite-energy positive densities is used. There is no global continuous PT map. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

lemma density_coefficient_conjugate (rho : FockDensity (ℕ × ℕ)) (p q : ℕ × ℕ) :
    (starRingEnd ℂ) (inner ℂ (ket p) (rho.operator (ket q)))=
      inner ℂ (ket q) (rho.operator (ket p)) := density_coefficient_star rho p q

variable (rho sigma : FockDensity (ℕ × ℕ))
  (he : HasFiniteFockEnergy rho.operator) (hf : HasFiniteFockEnergy sigma.operator)
  (hPT : HasReferencePartialTranspose rho.operator sigma.operator)

include hPT

lemma pt_entry (a b c d : ℕ) :
    inner ℂ (ket (a,c)) (sigma.operator (ket (b,d)))=
      inner ℂ (ket (a,d)) (rho.operator (ket (b,c))) := hPT a b c d

lemma pt_coefficient_diagonal (p : ℕ × ℕ) :
    inner ℂ (ket p) (sigma.operator (ket p))=inner ℂ (ket p) (rho.operator (ket p)) :=
  hPT p.1 p.1 p.2 p.2

theorem pt_annihilation_mean_system : annihilationMean sigma hf 0=annihilationMean rho he 0 := by
  rw [← (annihilation_mean_series sigma hf 0).tsum_eq,← (annihilation_mean_series rho he 0).tsum_eq]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,if_true,pt_entry rho sigma hPT]

theorem pt_annihilation_mean_reference : annihilationMean sigma hf 1=star (annihilationMean rho he 1) := by
  rw [← (annihilation_mean_series sigma hf 1).tsum_eq,← (annihilation_mean_series rho he 1).tsum_eq,tsum_star]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,show (1:Fin 2)≠0 by decide,if_false,pt_entry rho sigma hPT,
    Complex.star_def,map_mul,Complex.conj_ofReal,density_coefficient_conjugate]

theorem pt_normal_moment_diagonal (s : Fin 2) : normalMoment sigma hf s s=normalMoment rho he s s := by
  rw [← (normal_moment_series sigma hf s s).tsum_eq,← (normal_moment_series rho he s s).tsum_eq]
  apply tsum_congr
  intro p
  rw [pt_coefficient_diagonal rho sigma hPT (fockRaise s p)]

theorem pt_anomalous_moment_system : anomalousMoment sigma hf 0 0=anomalousMoment rho he 0 0 := by
  rw [← (anomalous_moment_series sigma hf 0 0).tsum_eq,← (anomalous_moment_series rho he 0 0).tsum_eq]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,if_true,pt_entry rho sigma hPT]

theorem pt_anomalous_moment_reference : anomalousMoment sigma hf 1 1=star (anomalousMoment rho he 1 1) := by
  rw [← (anomalous_moment_series sigma hf 1 1).tsum_eq,← (anomalous_moment_series rho he 1 1).tsum_eq,tsum_star]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,show (1:Fin 2)≠0 by decide,if_false,pt_entry rho sigma hPT,
    Complex.star_def,map_mul,Complex.conj_ofReal,density_coefficient_conjugate]

theorem pt_normal_moment_cross : normalMoment sigma hf 0 1=star (anomalousMoment rho he 0 1) := by
  rw [← (normal_moment_series sigma hf 0 1).tsum_eq,← (anomalous_moment_series rho he 0 1).tsum_eq,tsum_star]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,fockLadderWeight,fockOccupation,show (1:Fin 2)≠0 by decide,if_false,if_true,
    pt_entry rho sigma hPT,Complex.star_def,map_mul,Complex.conj_ofReal,density_coefficient_conjugate]

theorem pt_anomalous_moment_cross : anomalousMoment sigma hf 0 1=star (normalMoment rho he 0 1) := by
  rw [← (anomalous_moment_series sigma hf 0 1).tsum_eq,← (normal_moment_series rho he 0 1).tsum_eq,tsum_star]
  apply tsum_congr
  rintro ⟨m,n⟩
  simp only [fockRaise,fockLadderWeight,fockOccupation,show (1:Fin 2)≠0 by decide,if_false,if_true,
    pt_entry rho sigma hPT,Complex.star_def,map_mul,Complex.conj_ofReal,density_coefficient_conjugate]

end Inflation.Bosonic
