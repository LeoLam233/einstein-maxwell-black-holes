import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_ORIENTATION_BOX_R4
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two explicit true radial inverse clocks on the exterior
are C∞ on the whole positive overlap for both root types. -/
namespace EMClassification.KNConverse
open Set
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_outer_clock_and_azimuth_smooth
    (P:Parameters) (r:ℝ) (hr:outer P<r) :
    ContDiffAt ℝ ∞ (originalKNExteriorClockCorrection P) r ∧
      ContDiffAt ℝ ∞ (originalKNExteriorAzimuthCorrection P) r := by
  let a := outer P
  let b := innerRoot P
  have A0 : r-a≠0 := (sub_pos.mpr hr).ne'
  have B0 : r-b≠0 := (sub_pos.mpr ((kn_actual_outer_ge_inner P).trans_lt hr)).ne'
  have U (c:ℝ) : ContDiffAt ℝ ∞ (fun x:ℝ=>x-c) r := contDiffAt_id.sub contDiffAt_const
  have LA := (U a).log A0
  have LB := (U b).log B0
  by_cases H:a=b
  · have E : originalKNExteriorClockCorrection P=(fun x:ℝ=>
        x+2*a*Real.log (x-a)-radialA P a/(x-a)) := by
      funext x
      unfold originalKNExteriorClockCorrection
      rw [ite_eq_left H]
    have F : originalKNExteriorAzimuthCorrection P=(fun x:ℝ=> -P.spin/(x-a)) := by
      funext x
      unfold originalKNExteriorAzimuthCorrection
      rw [ite_eq_left H]
    rw [E,F]
    exact ⟨(contDiffAt_id.add (contDiffAt_const.mul LA)).sub (contDiffAt_const.div (U a) A0),
      contDiffAt_const.div (U a) A0⟩
  · have E : originalKNExteriorClockCorrection P=(fun x:ℝ=>
        x+(radialA P a/(a-b))*Real.log (x-a)-(radialA P b/(a-b))*Real.log (x-b)) := by
      funext x
      unfold originalKNExteriorClockCorrection
      rw [ite_eq_right H]
    have F : originalKNExteriorAzimuthCorrection P=(fun x:ℝ=>
        P.spin/(a-b)*(Real.log (x-a)-Real.log (x-b))) := by
      funext x
      unfold originalKNExteriorAzimuthCorrection
      rw [ite_eq_right H]
    rw [E,F]
    exact ⟨(contDiffAt_id.add (contDiffAt_const.mul LA)).sub (contDiffAt_const.mul LB),
      contDiffAt_const.mul (LA.sub LB)⟩

theorem kn_actual_signed_BL_transition_smoothOn
    (P:Parameters) (ε:ℝ) :
    ContDiffOn ℝ ∞ (originalKNSignedToBL P ε) (actualKNPositiveOrientationBox (outer P)) := by
  intro x hx
  have R := kn_actual_outer_clock_and_azimuth_smooth P (axisRead 1 x) hx.1
  let L0 : ℝ →L[ℝ] SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (ε • eAxis 0)
  let L3 : ℝ →L[ℝ] SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (ε • eAxis 3)
  have U : ContDiffAt ℝ ∞ (fun z=>axisRead 1 z) x := (axisRead 1).contDiff.contDiffAt
  have A : ContDiffAt ℝ ∞ (fun z=>L0 (originalKNExteriorClockCorrection P (axisRead 1 z))) x :=
    L0.contDiff.contDiffAt.comp x (R.1.comp x U)
  have B : ContDiffAt ℝ ∞ (fun z=>L3 (originalKNExteriorAzimuthCorrection P (axisRead 1 z))) x :=
    L3.contDiff.contDiffAt.comp x (R.2.comp x U)
  have E : originalKNSignedToBL P ε=(fun z=>z-L0 (originalKNExteriorClockCorrection P (axisRead 1 z))-
      L3 (originalKNExteriorAzimuthCorrection P (axisRead 1 z))) := by
    funext z
    simp [originalKNSignedToBL,L0,L3,smul_smul,mul_comm]
  rw [E]
  exact ((contDiffAt_id.sub A).sub B).contDiffWithinAt

theorem kn_actual_signed_BL_transition_maps_same_exterior
    (P:Parameters) (ε:ℝ) :
    MapsTo (originalKNSignedToBL P ε)
      (actualKNPositiveOrientationBox (outer P)) (actualKNPositiveOrientationBox (outer P)) := by
  intro x hx
  obtain ⟨R,Q⟩ := kn_actual_signed_to_BL_preserves_r_and_q P ε x
  change outer P<axisRead 1 (originalKNSignedToBL P ε x) ∧
    axisRead 2 (originalKNSignedToBL P ε x)∈Ioo (-1:ℝ) 1
  rw [R,Q]
  exact hx

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_outer_clock_and_azimuth_smooth
#print axioms EMClassification.KNConverse.kn_actual_signed_BL_transition_smoothOn
#print axioms EMClassification.KNConverse.kn_actual_signed_BL_transition_maps_same_exterior
