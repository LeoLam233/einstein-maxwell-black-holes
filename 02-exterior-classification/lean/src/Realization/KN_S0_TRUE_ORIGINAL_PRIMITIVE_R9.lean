import TOD2_REALIZATION_KN_OFFSHELL_TRUE_DENSITY_ETA_CURL_R7
import TOD2_REALIZATION_KN_OFFSHELL_S0_TRANSFORMED_COMPLEX_COEFFICIENT_R4

/-! The selected s=0 primitive in C30R is produced explicitly:
w=dτ−Dη has the true curl Θ₀ and the correct normalized time
slot on the original positive box. No gauge identity is assumed. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knSeedOriginalPrimitive (a:ℝ) (y:SpaceTimeModel) (j:KIx) : ℝ :=
  (knCot 0 j-knWrittenDensityEta a y j).re

theorem kn_seed_original_eta_is_real (a:ℝ) (y:SpaceTimeModel) (i:KIx) :
    (knWrittenEta a i y).im=0 := by
  rw [kn_actual_written_eta_read_positive_angle]
  let w := knEta a (-axisRead 2 y) i
  have h : star w=w := by unfold w; fin_cases i <;> simp [knEta,knCot]
  have e := congrArg Complex.im h
  change -w.im=w.im at e
  change w.im=0
  linarith only [e]

theorem kn_seed_original_primitive_same_complex_slots (a:ℝ) :
    (fun y=>realToComplexSlot (knSeedOriginalPrimitive a y))=
    (fun y j=>knCot 0 j-knWrittenDensityEta a y j) := by
  funext y j
  apply Complex.ext
  · simp [realToComplexSlot,knSeedOriginalPrimitive]
  · unfold realToComplexSlot knSeedOriginalPrimitive knWrittenDensityEta knWrittenComplexDensity
    rw [show star (knWrittenComplexU a y)=(starRingEnd ℂ) (knWrittenComplexU a y) from rfl,Complex.mul_conj]
    by_cases hj:j=0 <;> simp [knCot,hj,Complex.sub_im,Complex.mul_im,kn_seed_original_eta_is_real a y j,
      kn_seed_original_eta_is_real a y 0]

theorem kn_seed_original_primitive_normalized_time
    (a:ℝ) (y:SpaceTimeModel) :
    knSeedOriginalPrimitive a y 0=1-registeredAngleD (knWrittenComplexU a) (Real.pi/2) y := by
  have e : knWrittenEta a 0 y=1 := by simp [knWrittenEta,knCot]
  unfold knSeedOriginalPrimitive registeredAngleD knWrittenDensityEta knWrittenComplexDensity
  rw [kn_sZero_actual_angle_uses_U,e,
    show star (knWrittenComplexU a y)=(starRingEnd ℂ) (knWrittenComplexU a y) from rfl,Complex.mul_conj]
  simp [knCot,Complex.sub_re]

theorem kn_seed_original_primitive_true_curl
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) :
    dOne (dChartOne (fun z=>realToComplexSlot (knSeedOriginalPrimitive a z)) y)=
      registeredPrimitiveTheta (knWrittenComplexU a) (fun z=>scaleForm (-2) (actualKNWrittenPencil a z)) 0 y := by
  rw [kn_seed_original_primitive_same_complex_slots]
  funext i j
  have H (i j:KIx) :
      dSlot (fun z=>knCot 0 j-knWrittenDensityEta a z j) y i=
      -dSlot (fun z=>knWrittenDensityEta a z j) y i := by
    have Q : dSlot (fun z=>knCot 0 j-knWrittenDensityEta a z j) y i=
        dSlot (fun _=>knCot 0 j) y i-dSlot (fun z=>knWrittenDensityEta a z j) y i :=
      dSlot_sub i (differentiableAt_const _) (kn_actual_written_density_eta_first a y r0 i j).1
    rw [Q]
    simp [dSlot]
  have E : dOne (dChartOne (fun z j=>knCot 0 j-knWrittenDensityEta a z j) y) i j=
      -dOne (dChartOne (knWrittenDensityEta a) y) i j := by
    unfold dOne dChartOne
    rw [H,H]
    ring
  rw [E,kn_actual_written_density_eta_curl a y r0 i j,neg_neg,
    kn_sZero_actual_theta_is_twice_real_conjugate]
  let u := knWrittenComplexU a y
  let P := actualKNWrittenPencil a y i j
  have h : star (star u*P)=u*star P := by simp only [star_mul,star_star]; ring
  change star u*P+u*star P=((2*(star u*P).re:ℝ):ℂ)
  rw [←h]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,two_mul]
  ring

theorem kn_seed_original_primitive_actual_smooth
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i:KIx) :
    ContDiffAt ℝ ∞ (fun z=>knSeedOriginalPrimitive a z i) y := by
  let U := knWrittenComplexU a
  have hU : ContDiffAt ℝ ∞ U y := kn_actual_written_U_smooth_positive_radius a y r0
  have sU : ContDiffAt ℝ ∞ (fun z=>star (U z)) y :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp y hU
  have E : ContDiffAt ℝ ∞ (knWrittenEta a i) y := by
    unfold knWrittenEta
    have X : ContDiffAt ℝ ∞ (fun z=>knWrittenAngularX z) y := knWrittenAngularX.contDiff.contDiffAt
    exact contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_const.sub (X.pow 2))).mul contDiffAt_const)
  have R : ContDiffAt ℝ ∞ (fun z=>knCot 0 i-knWrittenDensityEta a z i) y :=
    contDiffAt_const.sub ((hU.mul sU).mul E)
  exact Complex.reCLM.contDiff.contDiffAt.comp y R

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_seed_original_primitive_normalized_time
#print axioms EMClassification.KNConverse.kn_seed_original_primitive_true_curl
#print axioms EMClassification.KNConverse.kn_seed_original_primitive_actual_smooth
