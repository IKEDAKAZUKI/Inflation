import Inflation.Bosonic.FockEnergy

/-! Index maps of the two oscillator ladders. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def fockOccupation (side : Fin 2) (p : ℕ × ℕ) : ℕ := if side=0 then p.1 else p.2
def fockRaise (side : Fin 2) (p : ℕ × ℕ) : ℕ × ℕ :=
  if side=0 then (p.1+1,p.2) else (p.1,p.2+1)
def fockLower (side : Fin 2) (p : ℕ × ℕ) : ℕ × ℕ :=
  if side=0 then (p.1-1,p.2) else (p.1,p.2-1)
lemma fock_raise_injective (side : Fin 2) : Function.Injective (fockRaise side) := by
  intro p q h
  by_cases hs : side=0
  · simpa only [fockRaise,if_pos hs,Prod.mk.injEq,Nat.add_right_cancel_iff,← Prod.ext_iff] using h
  · simpa only [fockRaise,if_neg hs,Prod.mk.injEq,Nat.add_right_cancel_iff,← Prod.ext_iff] using h

@[simp] lemma fock_lower_raise (side : Fin 2) (p : ℕ × ℕ) : fockLower side (fockRaise side p)=p := by
  by_cases hs : side=0 <;> simp [fockLower,fockRaise,hs]

@[simp] lemma fock_occupation_raise (side : Fin 2) (p : ℕ × ℕ) :
    fockOccupation side (fockRaise side p)=fockOccupation side p+1 := by
  by_cases hs : side=0 <;> simp [fockOccupation,fockRaise,hs]

lemma fock_raise_lower (side : Fin 2) (p : ℕ × ℕ) (h : fockOccupation side p≠0) :
    fockRaise side (fockLower side p)=p := by
  rcases p with ⟨m,n⟩
  by_cases hs : side=0
  · simp only [fockOccupation,if_pos hs] at h
    simp [fockRaise,fockLower,hs,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  · simp only [fockOccupation,if_neg hs] at h
    simp [fockRaise,fockLower,hs,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

lemma fock_occupation_le_energy (side : Fin 2) (p : ℕ × ℕ) :
    (fockOccupation side p:ℝ)+1≤fockEnergyWeight p := by
  by_cases hs : side=0 <;> simp [fockOccupation,fockEnergyWeight,hs] <;> positivity

lemma fock_raise_weight (side : Fin 2) (p : ℕ × ℕ) :
    fockEnergyWeight (fockRaise side p)=fockEnergyWeight p+1 := by
  by_cases hs : side=0 <;> simp [fockEnergyWeight,fockRaise,hs] <;> ring
lemma annihilation_coefficient_index (side : Fin 2) (psi : FockSpace (ℕ × ℕ)) (p : ℕ × ℕ) :
    annihilationCoefficient side psi p=(Real.sqrt (fockOccupation side p+1):ℂ)*psi (fockRaise side p) := by
  by_cases hs : side=0 <;> simp [annihilationCoefficient,fockOccupation,fockRaise,hs]

lemma creation_coefficient_index (side : Fin 2) (psi : FockSpace (ℕ × ℕ)) (p : ℕ × ℕ) :
    creationCoefficient side psi p=if fockOccupation side p=0 then 0
      else (Real.sqrt (fockOccupation side p):ℂ)*psi (fockLower side p) := by
  rcases p with ⟨m,n⟩
  by_cases hs : side=0
  · cases m <;> simp [creationCoefficient,fockOccupation,fockLower,hs]
  · cases n <;> simp [creationCoefficient,fockOccupation,fockLower,hs]

lemma fock_occupation_zero_of_not_range (side : Fin 2) (p : ℕ × ℕ)
    (h : p ∉ Set.range (fockRaise side)) : fockOccupation side p=0 := by
  by_contra hn
  exact h ⟨fockLower side p,fock_raise_lower side p hn⟩

end Inflation.Bosonic
