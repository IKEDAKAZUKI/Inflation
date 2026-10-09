import Inflation.Bosonic.WeylMomentTransport

/-! Identification of the original intrinsic output mean and covariance.
The output domain is first constructed from bounded characteristic quotients.
First derivatives and real polarization then identify every original entry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Inflation.Bosonic
open Filter Topology

def jointTransportedCovariance (K N V : JointPhaseMatrix) : JointPhaseMatrix :=
  K*V*K.transpose+N

lemma joint_transport_matrix_symmetric (K V N : JointPhaseMatrix)
    (hV : ∀ i j, V i j=V j i) (hN : ∀ i j, N i j=N j i) :
    ∀ i j, (K*V*K.transpose+N) i j=(K*V*K.transpose+N) j i := by
  have hv : V.transpose=V := by ext i j; exact hV j i
  have hn : N.transpose=N := by ext i j; exact hN j i
  have ht : (K*V*K.transpose+N).transpose=K*V*K.transpose+N := by
    rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hv,hn]
    simp only [mul_assoc]
  intro i j
  exact (congrFun (congrFun ht i) j).symm

lemma joint_raw_matrix_symmetric (V : JointPhaseMatrix) (d : JointQuadratureDirection)
    (hV : ∀ i j, V i j=V j i) :
    ∀ i j, jointRawMatrix V d i j=jointRawMatrix V d j i := by
  intro i j
  simp only [jointRawMatrix,hV i j,mul_comm (d i) (d j)]

/-- Unique first derivatives identify the actual means for every direction. -/
theorem intrinsic_mean_of_gaussian_weyl_transport (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (ho : HasFiniteFockEnergy sigma.operator)
    (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) :
    densityQuadratureMean sigma ho = K.mulVec (densityQuadratureMean rho he) := by
  have hm (a : JointQuadratureDirection) :
      (∑ i, a i*densityQuadratureMean sigma ho i) =
        ∑ i, jointWeylPullback K a i*densityQuadratureMean rho he i := by
    have hout := finite_energy_weyl_characteristic_derivative sigma ho a
    rw [density_raw_direction_mean] at hout
    have hin := transported_density_first_derivative rho sigma he K N hW a
    have hc := mul_left_cancel₀ Complex.I_ne_zero (hout.unique hin)
    exact Complex.ofReal_inj.mp hc
  funext i
  have h := hm (quadratureDirection i)
  rw [joint_pullback_mean] at h
  simpa [quadratureDirection] using h

/-- Every second raw moment belongs to the same original output operator. -/
theorem intrinsic_raw_form_of_gaussian_weyl_transport (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (ho : HasFiniteFockEnergy sigma.operator)
    (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) (a : JointQuadratureDirection) :
    jointQuadraticForm (jointRawMatrix (finiteEnergyCovariance sigma ho) (densityQuadratureMean sigma ho)) a =
      jointQuadraticForm (jointRawMatrix (finiteEnergyCovariance rho he) (densityQuadratureMean rho he))
        (jointWeylPullback K a)+jointQuadraticForm N a := by
  have h := tendsto_nhds_unique (finite_energy_weyl_quadratic_limit sigma ho a)
    (transported_density_quadratic_limit rho sigma he K N hW a)
  simpa only [density_raw_direction_square,jointQuadraticForm,jointRawMatrix] using h

/-- Polarization recovers the full intrinsic covariance, with input and output
means centered on their respective actual densities. -/
theorem intrinsic_covariance_of_gaussian_weyl_transport (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (ho : HasFiniteFockEnergy sigma.operator)
    (K N : JointPhaseMatrix) (hN : ∀ i j, N i j=N j i)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) :
    finiteEnergyCovariance sigma ho = jointTransportedCovariance K N (finiteEnergyCovariance rho he) := by
  have hm := intrinsic_mean_of_gaussian_weyl_transport rho sigma he ho K N hW
  have hraw : jointRawMatrix (finiteEnergyCovariance sigma ho) (densityQuadratureMean sigma ho) =
      jointRawMatrix (jointTransportedCovariance K N (finiteEnergyCovariance rho he))
        (K.mulVec (densityQuadratureMean rho he)) := by
    apply joint_symmetric_matrix_of_quadratic_form
    · exact joint_raw_matrix_symmetric _ _ (finite_energy_covariance_symmetric sigma ho)
    · exact joint_raw_matrix_symmetric _ _
        (joint_transport_matrix_symmetric K _ N (finite_energy_covariance_symmetric rho he) hN)
    · intro a
      rw [jointTransportedCovariance,joint_raw_form_transport]
      exact intrinsic_raw_form_of_gaussian_weyl_transport rho sigma he ho K N hW a
  ext i j
  have hij := congrFun (congrFun hraw i) j
  simp only [jointRawMatrix,hm] at hij
  exact add_right_cancel hij

/-- Original domain and all moments from bounded characteristic transport.
There is no output energy, covariance or rank assumption in this theorem. -/
theorem gaussian_weyl_transport_actual_moments (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (K N : JointPhaseMatrix)
    (hN : ∀ i j, N i j=N j i)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) :
    HasFiniteFockEnergy sigma.operator ∧
      HasFockCovariance sigma.operator (K.mulVec (densityQuadratureMean rho he))
        (jointTransportedCovariance K N (finiteEnergyCovariance rho he)) := by
  have ho := transported_density_finite_energy rho sigma he K N hW
  have hd := intrinsic_mean_of_gaussian_weyl_transport rho sigma he ho K N hW
  have hV := intrinsic_covariance_of_gaussian_weyl_transport rho sigma he ho K N hN hW
  have hc := finite_energy_density_covariance sigma ho
  rw [hd,hV] at hc
  exact ⟨ho,hc⟩

end Inflation.Bosonic
