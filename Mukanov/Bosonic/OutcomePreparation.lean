import Mukanov.Bosonic.RealL2Dyads
import Mukanov.Bosonic.TensorObservables

/-! Actual outcome-dependent pure-state insertion on real-line L2 fibres.
The output map is an isometry and retains arbitrary reference fibres. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

lemma fock_product_bounded_bilinear {ι κ : Type*} :
    IsBoundedBilinearMap ℂ (fun p : FockSpace ι × FockSpace κ => fockProduct p.1 p.2) where
  add_left := fun x y z => (fockRightEmbed z).map_add x y
  smul_left := fock_product_smul_left
  add_right := fun x y z => (fockLeftEmbed x).map_add y z
  smul_right := fock_product_smul_right
  bound := ⟨1,by norm_num,fun x y => by simp only [one_mul,fock_product_norm,le_refl]⟩

lemma fock_product_continuous {ι κ : Type*} :
    Continuous (fun p : FockSpace ι × FockSpace κ => fockProduct p.1 p.2) :=
  fock_product_bounded_bilinear.continuous

section Preparation
variable {ι κ : Type*} (out : ℝ → FockSpace ι) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
include hout hn

lemma outcome_preparation_memLp (f : RealL2 (FockSpace κ)) :
    MemLp (fun q : ℝ => fockProduct (out q) (f q)) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c:=1)
    (fock_product_continuous.comp_aestronglyMeasurable
      (hout.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
  filter_upwards [] with q
  simp only [fock_product_norm,hn,one_mul,le_refl]

def outcomePreparationValue (f : RealL2 (FockSpace κ)) : RealL2 (FockSpace (ι × κ)) :=
  (outcome_preparation_memLp out hout hn f).toLp (fun q => fockProduct (out q) (f q))

lemma outcome_preparation_value_ae (f : RealL2 (FockSpace κ)) :
    (outcomePreparationValue out hout hn f : ℝ → FockSpace (ι × κ)) =ᵐ[volume]
      fun q => fockProduct (out q) (f q) :=
  (outcome_preparation_memLp out hout hn f).coeFn_toLp

lemma outcome_preparation_value_add (f g : RealL2 (FockSpace κ)) :
    outcomePreparationValue out hout hn (f+g)=
      outcomePreparationValue out hout hn f+outcomePreparationValue out hout hn g := by
  apply Lp.ext
  filter_upwards [outcome_preparation_value_ae out hout hn (f+g),
    outcome_preparation_value_ae out hout hn f,outcome_preparation_value_ae out hout hn g,
    Lp.coeFn_add f g,Lp.coeFn_add (outcomePreparationValue out hout hn f)
      (outcomePreparationValue out hout hn g)] with q h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1,h5,h2,h3,h4]
  exact (fockLeftEmbed (out q)).map_add _ _

lemma outcome_preparation_value_smul (c : ℂ) (f : RealL2 (FockSpace κ)) :
    outcomePreparationValue out hout hn (c • f)=c • outcomePreparationValue out hout hn f := by
  apply Lp.ext
  filter_upwards [outcome_preparation_value_ae out hout hn (c • f),
    outcome_preparation_value_ae out hout hn f,Lp.coeFn_smul c f,
    Lp.coeFn_smul c (outcomePreparationValue out hout hn f)] with q h1 h2 h3 h4
  simp only [Pi.smul_apply] at h3 h4
  rw [h1,h4,h2,h3,fock_product_smul_right]

lemma outcome_preparation_value_norm (f : RealL2 (FockSpace κ)) :
    ‖outcomePreparationValue out hout hn f‖=‖f‖ := by
  have he : ‖outcomePreparationValue out hout hn f‖^2=‖f‖^2 := by
    rw [← real_L2_square_integral,← real_L2_square_integral]
    apply integral_congr_ae
    filter_upwards [outcome_preparation_value_ae out hout hn f] with q hq
    rw [hq,fock_product_norm,hn,one_mul]
  nlinarith [norm_nonneg f,norm_nonneg (outcomePreparationValue out hout hn f)]

def outcomePreparationIsometry : RealL2 (FockSpace κ) →ₗᵢ[ℂ] RealL2 (FockSpace (ι × κ)) where
  toFun := outcomePreparationValue out hout hn
  map_add' := outcome_preparation_value_add out hout hn
  map_smul' := outcome_preparation_value_smul out hout hn
  norm_map' := outcome_preparation_value_norm out hout hn

lemma outcome_preparation_ae (f : RealL2 (FockSpace κ)) :
    (outcomePreparationIsometry out hout hn f : ℝ → FockSpace (ι × κ)) =ᵐ[volume]
      fun q => fockProduct (out q) (f q) :=
  outcome_preparation_value_ae out hout hn f

end Preparation
end Mukanov.Bosonic
