import integration_tod3.RestActualStationaryChartBook
import integration_tod3.RestActualAnnularQuadraticHolder

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualCyclicSpatial (B : Cov2) (z : SpaceTimeModel) : Ix3→ℝ :=
  ![B z 2 3,B z 3 1,B z 1 2]

theorem rest_actual_raise_cyclic_spatial_close
    (g B : Cov2) (z : SpaceTimeModel) (K e : ℝ)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hD : ∀ a b,|restWrittenMetricInv g z a b-originalRestFlatMetric a b|≤e)
    (i : Ix3) :
    |restActualCyclicSpatial (raiseTwo g B) z i-restActualCyclicSpatial B z i|≤
      e*(K+1)*restMaxwellAllSlotSize (B z) := by
  have Q (a b : Ix3) := rest_actual_Maxwell_raised_minus_flat_price g B z K e hQ hD a.succ b.succ
  simp_rw [rest_flat_raised_spatial_same_slot] at Q
  fin_cases i
  · exact Q 1 2
  · exact Q 2 0
  · exact Q 0 1

theorem rest_actual_cyclic_hodge_time_with_true_density
    (g B : Cov2) (z : SpaceTimeModel)
    (skew : ∀ a b,B z a b= -B z b a) (i : Ix3) :
    hodgeTwo g B z 0 i.succ=Real.sqrt (-(g z).det)*restActualCyclicSpatial (raiseTwo g B) z i := by
  obtain ⟨H₁,H₂,H₃⟩ := rest_actual_Hodge_cyclic_time_slots g B z skew
  fin_cases i
  · exact H₁
  · exact H₂
  · exact H₃

theorem rest_actual_physical_signed_two_Hodge_on_same_field
    (g F : Cov2) (z : SpaceTimeModel) (s : ℝ) (hs : s=1 ∨ s= -1)
    (J : FourMatrix) (J0 : IsUnit J.det) (hJ : g z=J.transpose*ηLorentzFour*J)
    (hSk : ∀ a b,F z a b= -F z b a) :
    restWrittenSignedDual s g (restWrittenSignedDual s g F) z= -F z := by
  unfold restWrittenSignedDual
  rw [rest_written_Hodge_constant_scale,rest_written_actual_Hodge_square g F z J J0 hJ hSk,smul_smul]
  have E : s*s=1 := by rcases hs with H | H <;> norm_num [H]
  rw [E,one_smul]

/-! Physical flux slots with the same orientation sign as the
two potentials. The sign is +∂ᵢIm Φ for the oriented magnetic
flux and −∂ᵢRe Φ for the oriented electric flux. Multiplying
by the original volume density gives the exact connection
before the asymptotic errors are estimated. -/
theorem rest_actual_two_charge_slots_read_same_potential_gradients
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (z : SpaceTimeModel) (hz : z∈V) (K e P : ℝ) (P0 : 0≤P) (i : Ix3)
    (hQ : ∀ a b,|restWrittenMetricInv C.metric z a b|≤K)
    (hD : ∀ a b,|restWrittenMetricInv C.metric z a b-originalRestFlatMetric a b|≤e)
    (hρ : Real.sqrt (-(C.metric z).det)≤P) :
    let B := restWrittenSignedDual C.orientation C.metric C.faraday
    let ρ := Real.sqrt (-(C.metric z).det)
    |ρ*C.orientation*restActualCyclicSpatial C.faraday z i-chartPartial C.magnetic z i.succ|≤
       P*(e*(K+1)*restMaxwellAllSlotSize (C.faraday z)) ∧
    |ρ*C.orientation*restActualCyclicSpatial B z i+chartPartial C.electric z i.succ|≤
       P*(e*(K+1)*restMaxwellAllSlotSize (B z)) := by
  let g := C.metric
  let F := C.faraday
  let σ := C.orientation
  let B := restWrittenSignedDual σ g F
  let ρ := Real.sqrt (-(g z).det)
  have σ1 : |σ|=1 := by rcases C.sign with H | H <;> simp [σ,H]
  have hF := rest_actual_cyclic_hodge_time_with_true_density g F z (C.skew z hz) i
  have hS (a b : Ix4) : B z a b= -B z b a :=
    rest_actual_stationary_twoForm_skew C true z hz a b
  have hB := rest_actual_cyclic_hodge_time_with_true_density g B z hS i
  obtain ⟨J,J0,hJ⟩ := C.LorentzFrame z hz
  have H := rest_actual_physical_signed_two_Hodge_on_same_field g F z σ C.sign J J0 hJ (C.skew z hz)
  have M : chartPartial C.magnetic z i.succ=ρ*σ*restActualCyclicSpatial (raiseTwo g F) z i := by
    rw [C.magneticRead z hz i.succ]
    change σ*hodgeTwo g F z 0 i.succ=_
    rw [hF]
    change σ*(ρ*restActualCyclicSpatial (raiseTwo g F) z i)=_
    ring
  have E : chartPartial C.electric z i.succ= -(ρ*σ*restActualCyclicSpatial (raiseTwo g B) z i) := by
    have J := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M 0 i.succ) H
    change σ*hodgeTwo g B z 0 i.succ= -F z 0 i.succ at J
    have P : chartPartial C.electric z i.succ=F z 0 i.succ := C.electricRead z hz i.succ
    rw [hB,←P] at J
    change σ*(ρ*restActualCyclicSpatial (raiseTwo g B) z i)= -chartPartial C.electric z i.succ at J
    linarith only [J]
  have price (A : Cov2) :
      |ρ*σ*restActualCyclicSpatial A z i-ρ*σ*restActualCyclicSpatial (raiseTwo g A) z i|≤
        P*(e*(K+1)*restMaxwellAllSlotSize (A z)) := by
    rw [←mul_sub,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),σ1,mul_one,abs_sub_comm]
    exact mul_le_mul hρ (rest_actual_raise_cyclic_spatial_close g A z K e hQ hD i) (abs_nonneg _) P0
  refine ⟨?_,?_⟩
  · rw [M]
    exact price F
  · rw [E,←sub_eq_add_neg]
    exact price B

#print axioms rest_actual_raise_cyclic_spatial_close
#print axioms rest_actual_physical_signed_two_Hodge_on_same_field
#print axioms rest_actual_two_charge_slots_read_same_potential_gradients
end
end EMClassification.Tod3.RestHarmonic