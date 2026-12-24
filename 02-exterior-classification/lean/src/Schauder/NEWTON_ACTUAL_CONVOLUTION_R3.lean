import TOD4_SCHAUDER_NEWTON_ACTUAL_THIRD_R5
import TOD4_GRAPH_OUTER_HEIGHT_RADIAL_R3
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The true Newton kernel is locally integrable on actual R³,
and convolution against the same compact smooth source is smooth
with every directional derivative read in that source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal Convolution
noncomputable section

theorem actualNewton_potential_length (x : SpaceModel) :
    graphNewtonPotential x = -graphNewtonScale * ‖x‖⁻¹ := by
  unfold graphNewtonPotential
  rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg x),
    show (↑(2:ℕ):ℝ)*(-(1/2):ℝ)= -1 by norm_num,Real.rpow_neg_one]

theorem actualNewton_gradient_locally_majorized (x : SpaceModel) (i : Ix3) :
    |graphNewtonGradient x i|≤graphNewtonScale*(graphRadialNear ‖x‖+1) := by
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  by_cases hx : x=0
  · subst x
    have h0 : (0 : SpaceModel) i=0 := rfl
    rw [graphNewtonGradient,h0,mul_zero,abs_zero,norm_zero]
    apply mul_nonneg hc
    have hn : 0≤graphRadialNear 0 := indicator_nonneg (fun q _=>inv_nonneg.mpr (sq_nonneg q)) _
    linarith only [hn]
  let r := ‖x‖
  have hr : 0<r := norm_pos_iff.mpr hx
  have hPow : graphNewtonQ x^(-(3/2):ℝ)=(r^3)⁻¹ := by
    rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg x),
      show (↑(2:ℕ):ℝ)*(-(3/2):ℝ)= -3 by norm_num,Real.rpow_neg (norm_nonneg x)]
    norm_num [r]
  rw [graphNewtonGradient,abs_mul,abs_mul,abs_of_nonneg hc,hPow,abs_of_nonneg (by positivity : 0≤(r^3)⁻¹)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have B := mul_le_mul_of_nonneg_left (actualNewton_coordinate_abs_le_norm x i)
    (by positivity : 0≤(r^3)⁻¹)
  have C : (r^3)⁻¹*r=(r^2)⁻¹ := by field_simp [hr.ne']
  change (r^3)⁻¹*|x i|≤graphRadialNear r+1
  apply B.trans
  rw [C]
  by_cases hn : r<1
  · have hp : r∈Ioo (0:ℝ) 1 := ⟨hr,hn⟩
    rw [graphRadialNear,indicator_of_mem hp]
    linarith
  · have hn' : r∉Ioo (0:ℝ) 1 := fun h=>hn h.2
    rw [graphRadialNear,indicator_of_notMem hn',zero_add]
    apply (inv_le_one₀ (by positivity : 0<r^2)).mpr
    have h : 1≤r := le_of_not_gt hn
    nlinarith only [h,sq_nonneg (r-1)]

theorem actualNewton_potential_locally_majorized (x : SpaceModel) :
    |graphNewtonPotential x|≤graphNewtonScale*(graphRadialNear ‖x‖+1) := by
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  rw [actualNewton_potential_length,abs_mul,abs_neg,abs_of_nonneg hc,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  apply mul_le_mul_of_nonneg_left _ hc
  let r := ‖x‖
  by_cases h0 : r=0
  · change r⁻¹≤graphRadialNear r+1
    rw [h0,inv_zero,graphRadialNear,indicator_of_notMem (by simp : (0:ℝ)∉Ioo (0:ℝ) 1)]
    norm_num
  have hr : 0<r := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
  change r⁻¹≤graphRadialNear r+1
  by_cases hn : r<1
  · have hp : r∈Ioo (0:ℝ) 1 := ⟨hr,hn⟩
    have hs : r^2≤r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hn.le)]
    have B : r⁻¹≤(r^2)⁻¹ := (inv_le_inv₀ hr (sq_pos_of_pos hr)).2 hs
    exact B.trans (by rw [graphRadialNear,indicator_of_mem hp]; linarith)
  · have hn' : r∉Ioo (0:ℝ) 1 := fun h=>hn h.2
    rw [graphRadialNear,indicator_of_notMem hn',zero_add]
    exact (inv_le_one₀ hr).mpr (le_of_not_gt hn)

theorem actualNewton_locally_integrable_core
    (F : SpaceModel→ℝ) (hF : Measurable F)
    (hPrice : ∀ x,|F x|≤graphNewtonScale*(graphRadialNear ‖x‖+1)) :
    LocallyIntegrable F (volume : Measure SpaceModel) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let : IsFiniteMeasure ((volume : Measure SpaceModel).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hI : Integrable (fun x : SpaceModel=>graphNewtonScale*(graphRadialNear ‖x‖+1))
      ((volume : Measure SpaceModel).restrict K) :=
    (graphRadialNear_integrable_exact.1.restrict.add (integrable_const _)).const_mul _
  exact hI.mono' hF.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hPrice x)

theorem actualNewton_potential_locally_integrable :
    LocallyIntegrable graphNewtonPotential (volume : Measure SpaceModel) := by
  refine actualNewton_locally_integrable_core _ ?_ actualNewton_potential_locally_majorized
  have hEq := funext actualNewton_potential_length
  rw [hEq]
  exact measurable_const.mul measurable_norm.inv

theorem actualNewton_gradient_locally_integrable (i : Ix3) :
    LocallyIntegrable (fun x=>graphNewtonGradient x i) (volume : Measure SpaceModel) := by
  refine actualNewton_locally_integrable_core _ ?_ (fun x=>actualNewton_gradient_locally_majorized x i)
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have h : Measurable graphNewtonQ := by
    rw [show graphNewtonQ=(fun x : SpaceModel=>‖x‖^2) from funext graphNewtonQ_norm]
    exact measurable_norm.pow_const _
  exact (measurable_const.mul (h.pow_const _)).mul P.continuous.measurable

def graphNewtonConvolution (u : SpaceModel→ℝ) : SpaceModel→ℝ :=
  graphNewtonPotential ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u

theorem actualNewton_convolution_smooth (u : SpaceModel→ℝ)
    (hU : HasCompactSupport u) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (graphNewtonConvolution u) :=
  hU.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) actualNewton_potential_locally_integrable hu

theorem actualNewton_convolution_directional (u : SpaceModel→ℝ) (a x : SpaceModel)
    (hU : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    fderiv ℝ (graphNewtonConvolution u) x a = graphNewtonConvolution (fun y=>fderiv ℝ u y a) x := by
  let L : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.mul ℝ ℝ
  have h := (hU.hasFDerivAt_convolution_right L actualNewton_potential_locally_integrable hu x).fderiv
  change fderiv ℝ (graphNewtonConvolution u) x=_ at h
  rw [h,convolution_precompR_apply L actualNewton_potential_locally_integrable (hU.fderiv ℝ)
    (hu.continuous_fderiv one_ne_zero)]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_potential_locally_integrable
#print axioms EMClassification.Tod4.actualNewton_gradient_locally_integrable
#print axioms EMClassification.Tod4.actualNewton_convolution_smooth
#print axioms EMClassification.Tod4.actualNewton_convolution_directional
