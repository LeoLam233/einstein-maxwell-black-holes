import integration_tod3.RestNewtonActualWeightedCentered
import integration_tod3.RestNewtonActualCriticalMonopole

/-! The correction for genuine harmonic coordinates has a non-L¹
source. Subtracting the kernel at x=0 gives its actual integrable
far tail, with the original O(R^{1-δ}) value and O(R^{-δ}) slope
scales. This is a different kernel subtraction from the mass moment. -/
namespace EMClassification
open Set MeasureTheory Metric
open Tod3.RestNewton Tod4
open scoped BigOperators ENNReal
noncomputable section
set_option autoImplicit false

def normActualHarmonicAnchoredKernel (x y:SpaceModel) : ℝ :=
  graphNewtonPotential (x-y)-graphNewtonPotential (-y)

theorem norm_actual_harmonic_anchored_kernel_far_bound
    (x y:SpaceModel) (hy:0<‖y‖) (h:2*‖x‖≤‖y‖) :
    |normActualHarmonicAnchoredKernel x y|≤
      (2*graphNewtonScale*‖x‖)*‖y‖^(-2:ℝ) := by
  have V := actual_rest_inner_subtracted_kernel_price (-y) (-x)
    (by simpa only [norm_neg] using hy) (by rw [norm_neg,norm_neg];linarith)
  unfold actualRestNewtonRenormalizedKernel at V
  rw [show (-y)-(-x)=x-y by abel] at V
  unfold normActualHarmonicAnchoredKernel
  rw [actualNewton_potential_length,actualNewton_potential_length]
  have E : -graphNewtonScale*‖x-y‖⁻¹-(-graphNewtonScale*‖-y‖⁻¹)=
      -graphNewtonScale*actualRestNewtonRenormalizedKernel (-y) (-x) := by
    rw [actualRestNewtonRenormalizedKernel,show (-y)-(-x)=x-y by abel]
    ring
  rw [E,abs_mul,abs_neg,abs_of_nonneg (show 0≤graphNewtonScale by unfold graphNewtonScale;positivity)]
  simp only [norm_neg] at V
  change graphNewtonScale*|‖(-y)-(-x)‖⁻¹-‖-y‖⁻¹|≤_
  rw [show (-y)-(-x)=x-y by abel,norm_neg]
  have pp : ‖y‖^(-2:ℝ)=(‖y‖^2)⁻¹ := by
    rw [show (-2:ℝ)=-(2:ℝ) by ring,Real.rpow_neg hy.le,Real.rpow_two]
  calc
    _≤graphNewtonScale*(2*‖x‖/‖y‖^2) :=
      mul_le_mul_of_nonneg_left V (by unfold graphNewtonScale;positivity)
    _=(2*graphNewtonScale*‖x‖)*‖y‖^(-2:ℝ) := by rw [pp,div_eq_mul_inv];ring

theorem norm_actual_harmonic_anchored_source_far_tail
    (f:SpaceModel→ℝ) (x:SpaceModel) (R δ C:ℝ) (R0:0<R)
    (edges:2*‖x‖≤R) (δ0:0<δ) (C0:0≤C)
    (fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let S : Set SpaceModel := {y|R<‖y‖}
    Integrable ((S).indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)) volume ∧
      (∫ y,|(S.indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)) y|)
      ≤(2*graphNewtonScale*‖x‖*C)*((4*Real.pi)*R^(-δ)/δ) := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let E := S.indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)
  let c := 2*graphNewtonScale*‖x‖*C
  let Q := fun y:SpaceModel=>actualRestRadialTail R (-3-δ) ‖y‖
  have K := actual_rest_true_radial_power_tail_integrable R (-3-δ) R0 (by linarith)
  have cs : 0≤c := by unfold c graphNewtonScale;positivity
  have Ms : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have N : Measurable graphNewtonPotential := by
    have E0 : graphNewtonPotential=(fun z:SpaceModel=>-graphNewtonScale*‖z‖⁻¹) := by
      funext z
      exact actualNewton_potential_length z
    rw [E0]
    exact measurable_const.mul measurable_norm.inv
  have EM : Measurable E :=
    (((N.comp (measurable_const.sub measurable_id)).sub (N.comp measurable_id.neg)).mul fm).indicator Ms
  have Dom (y:SpaceModel) : |E y|≤c*Q y := by
    by_cases Hs:y∈S
    · have h0 : 0<‖y‖ := R0.trans Hs
      rw [show E y=normActualHarmonicAnchoredKernel x y*f y from indicator_of_mem Hs _,
        show Q y=‖y‖^(-3-δ) from indicator_of_mem (show ‖y‖∈Ioi R from Hs) _,abs_mul]
      calc
        _≤((2*graphNewtonScale*‖x‖)*‖y‖^(-2:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_harmonic_anchored_kernel_far_bound x y h0 (edges.trans Hs.le))
            (H y Hs) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=c*‖y‖^(-3-δ) := by
          unfold c
          rw [←show (-(2:ℝ))+(-1-δ)=(-3-δ) by ring, Real.rpow_add h0]
          ring
    · rw [show E y=0 from indicator_of_notMem Hs _,
        show Q y=0 from indicator_of_notMem (show ‖y‖∉Ioi R from Hs) _,abs_zero,mul_zero]
  have L : Integrable E volume := (K.1.const_mul c).mono' EM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact Dom y)
  refine ⟨L,?_⟩
  have B := integral_mono L.abs (K.1.const_mul c) Dom
  have P : (∫ y,c*Q y)=c*((4*Real.pi)*R^(-δ)/δ) := by
    rw [integral_const_mul,K.2,show (-3-δ)+3= -δ by ring,neg_neg]
  rw [P] at B
  exact B

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_anchored_kernel_far_bound
#print axioms EMClassification.norm_actual_harmonic_anchored_source_far_tail
