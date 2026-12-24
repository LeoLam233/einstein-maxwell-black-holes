import TOD2_REALIZATION_KN_OPPOSITE_SIGN_ACTUAL_TIME_PRIMITIVE_R2
import TOD2_REALIZATION_KN_SIGNED_PHYSICAL_COLLAR_R9
import integration_tod3.StationaryActualCoordinateJets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The same actual collar transition is a smooth radial shear:
t=w−s∫A/Δ and φ=ψ−s∫a/Δ. Both simple and double outer roots
are retained and evaluated only on their original positive overlap. -/
namespace EMClassification.KNConverse
open Set Filter
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def originalKNExteriorAzimuthCorrection (P:Parameters) (r:ℝ) : ℝ :=
  let a := outer P
  let b := innerRoot P
  if a=b then -P.spin/(r-a)
  else P.spin/(a-b)*(Real.log (r-a)-Real.log (r-b))

theorem kn_actual_azimuth_correction_has_original_derivative
    (P:Parameters) (r:ℝ) (hr:outer P<r) :
    HasDerivAt (originalKNExteriorAzimuthCorrection P) (P.spin/radialDelta P r) r := by
  let a := outer P
  let b := innerRoot P
  have ab : b≤a := kn_actual_outer_ge_inner P
  have A0 : 0<r-a := sub_pos.mpr hr
  have B0 : 0<r-b := sub_pos.mpr (ab.trans_lt hr)
  have d (c:ℝ) : HasDerivAt (fun y:ℝ=>y-c) 1 r := by
    simpa only [id,sub_zero] using ((hasDerivAt_id r).sub_const c)
  have l (c:ℝ) (hc:r-c≠0) : HasDerivAt (fun y:ℝ=>Real.log (y-c)) (r-c)⁻¹ r := by
    have q := (Real.hasDerivAt_log hc).comp r (d c)
    simpa only [Function.comp_def,mul_one,one_div] using q
  have E : radialDelta P r=(r-a)*(r-b) := (kn_original_root_exact_and_nonnegative P r).1
  by_cases e:a=b
  · have eq : originalKNExteriorAzimuthCorrection P=(fun y=> -P.spin/(y-a)) := by
      unfold originalKNExteriorAzimuthCorrection
      funext y
      rw [ite_eq_left e]
    rw [eq]
    apply ((hasDerivAt_const r (-P.spin)).div (d a) A0.ne').congr_deriv
    rw [E,←e]
    field_simp [A0.ne']
    ring
  · have eq : originalKNExteriorAzimuthCorrection P=
      (fun y=>P.spin/(a-b)*(Real.log (y-a)-Real.log (y-b))) := by
      unfold originalKNExteriorAzimuthCorrection
      funext y
      rw [ite_eq_right e]
    rw [eq]
    apply (((l a A0.ne').sub (l b B0.ne')).const_mul (P.spin/(a-b))).congr_deriv
    rw [E]
    field_simp [A0.ne',B0.ne',sub_ne_zero.mpr e]
    ring

def originalKNSignedToBL (P:Parameters) (s:ℝ) (x:SpaceTimeModel) : SpaceTimeModel :=
  x-(s*originalKNExteriorClockCorrection P (axisRead 1 x)) • eAxis 0-
    (s*originalKNExteriorAzimuthCorrection P (axisRead 1 x)) • eAxis 3

theorem kn_actual_signed_to_BL_preserves_r_and_q
    (P:Parameters) (s:ℝ) (x:SpaceTimeModel) :
    axisRead 1 (originalKNSignedToBL P s x)=axisRead 1 x ∧
      axisRead 2 (originalKNSignedToBL P s x)=axisRead 2 x := by
  unfold originalKNSignedToBL
  constructor <;> simp [axisRead,eAxis]

theorem kn_actual_signed_to_BL_chart_jacobian
    (P:Parameters) (s:ℝ) (x:SpaceTimeModel) (hr:outer P<axisRead 1 x) (i j:Ix4) :
    actualChartJacobian (originalKNSignedToBL P s) x i j=
      (if i=j then 1 else 0)-
        (if i=0∧j=1 then s*(radialA P (axisRead 1 x)/radialDelta P (axisRead 1 x)) else 0)-
        (if i=3∧j=1 then s*(P.spin/radialDelta P (axisRead 1 x)) else 0) := by
  let r := axisRead 1 x
  let R := originalKNExteriorClockCorrection P
  let S := originalKNExteriorAzimuthCorrection P
  have RA := (kn_actual_clock_correction_has_original_derivative P r hr).hasFDerivAt.comp x
    ((axisRead 1).hasFDerivAt)
  have SA := (kn_actual_azimuth_correction_has_original_derivative P r hr).hasFDerivAt.comp x
    ((axisRead 1).hasFDerivAt)
  let v0 : ℝ→L[ℝ]SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (s • eAxis 0)
  let v3 : ℝ→L[ℝ]SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (s • eAxis 3)
  let V := (hasFDerivAt_id x).sub (v0.hasFDerivAt.comp x RA) |>.sub (v3.hasFDerivAt.comp x SA)
  have E : (fun x=>x-v0 (R (axisRead 1 x))-v3 (S (axisRead 1 x)))=originalKNSignedToBL P s := by
    funext y
    simp [originalKNSignedToBL,v0,v3,R,S,smul_smul,mul_comm]
  have D := V
  change HasFDerivAt (fun x=>x-v0 (R (axisRead 1 x))-v3 (S (axisRead 1 x))) _ x at D
  rw [E] at D
  rw [actual_axis_jacobian _ _ D.differentiableAt,D.fderiv]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,v0,v3,ContinuousLinearMap.toSpanSingleton_apply,smul_smul]
  fin_cases i <;> fin_cases j <;> simp [axisRead,eAxis,r,mul_comm,mul_left_comm]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_azimuth_correction_has_original_derivative
#print axioms EMClassification.KNConverse.kn_actual_signed_to_BL_preserves_r_and_q
#print axioms EMClassification.KNConverse.kn_actual_signed_to_BL_chart_jacobian
