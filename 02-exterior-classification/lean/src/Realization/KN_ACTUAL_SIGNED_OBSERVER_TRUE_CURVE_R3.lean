import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_OBSERVER_RADIAL_CURVE_R3
import TOD2_REALIZATION_KN_ACTUAL_COLLAR_OBSERVER_AND_CLOCK_CONE_R4
import TOD2_REALIZATION_ACTUAL_SMOOTH_JOINT_FAMILY_VELOCITY_R2
import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION
import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLARS_HAUSDORFF_R7

/-! One genuine smooth signed observer field crosses the physical
root on either collar. It pays the exact same time, affine radial,
and angular differential rows as the already verified causal cone. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

def knActualSignedObserverCurve (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1)
    (x:KNSignedCollarCarrier lo hi) (t:ℝ) : KNSignedCollarCarrier lo hi :=
  let r:=x.2.1.val
  (x.1+t,⟨knActualSignedObserverRadius lo hi ε r t,
    kn_actual_signed_observer_radius_remains_in_exact_original_open_band lo hi ε r t x.2.1.property eps⟩,
    knRotateUnitDirection (P.spin/radialA P r*t) x.2.2)

theorem kn_actual_signed_observer_curve_at_zero
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (x:KNSignedCollarCarrier lo hi) :
    knActualSignedObserverCurve P lo hi ε eps x 0=x := by
  apply Prod.ext
  · exact add_zero _
  apply Prod.ext
  · apply Subtype.ext
    exact (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi ε x.2.1.val x.2.1.property).1
  · simp [knActualSignedObserverCurve,kn_actual_unit_direction_rotation_zero]

theorem kn_actual_signed_observer_jointly_smooth_in_published_atlas
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (lo0:0≤lo) :
    let C:=KNTrueOpenProduct (knSignedOpenRadial lo hi)
    let _ : ChartedSpace KNFourProductModel C:=knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E C:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞ (fun x:ℝ×C=>(show C from knActualSignedObserverCurve P lo hi ε eps x.2 x.1)) := by
  let C:=KNTrueOpenProduct (knSignedOpenRadial lo hi)
  let U:=knSignedOpenRadial lo hi
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let I:=RModel.prod STModel
  let X:=ℝ×C
  let f:=fun z:X=>(show C from knActualSignedObserverCurve P lo hi ε eps z.2 z.1)
  let r:=fun z:X=>z.2.2.1.val
  let n:=fun z:X=>z.2.2.2
  let w:=fun z:X=>P.spin/radialA P (r z)*z.1
  let dr:=fun z:X=>knActualSignedObserverRadius lo hi ε (r z) z.1
  change ContMDiff I STModel ∞ f
  have obs (i:Fin 5) : ContMDiff I RModel ∞ (fun z:X=>knGenuineProductObservations U i z.2) :=
    (kn_actual_open_product_observations_smooth_in_same_atlas U i).comp contMDiff_snd
  have R : ContMDiff I RModel ∞ r := obs 1
  have N (i:Fin 3) : ContMDiff I RModel ∞ (fun z:X=>(n z).val i) := obs i.succ.succ
  have T : ContMDiff I RModel ∞ (fun z:X=>z.2.1+z.1) := (obs 0).add contMDiff_fst
  have WD : ContMDiff I RModel ∞ w := by
    intro z
    let a:=fun r:ℝ=>P.spin/radialA P r
    have nr : 0<r z := lo0.trans_lt z.2.2.1.property.1
    have A : ContDiffAt ℝ ∞ (radialA P) (r z) := by
      unfold radialA
      exact (contDiffAt_id.pow 2).add contDiffAt_const
    have A0 : radialA P (r z)≠0 := by unfold radialA; positivity
    have V : ContDiffAt ℝ ∞ a (r z) := contDiffAt_const.div A A0
    exact (V.contMDiffAt.comp z R.contMDiffAt).smul contMDiff_fst.contMDiffAt
  have DR : ContMDiff I RModel ∞ dr := by
    intro z
    exact ((kn_actual_signed_observer_radius_is_jointly_smooth_inside_original_band
      lo hi ε (r z) z.1 z.2.2.1.property).contMDiffAt).comp z ((R.prodMk_space contMDiff_fst).contMDiffAt)
  have FC : Continuous f := by
    have N0 : Continuous n := continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact T.continuous.prodMk
      ((DR.continuous.subtype_mk _).prodMk (kn_actual_unit_direction_rotation_continuous.comp (WD.continuous.prodMk N0)))
  apply kn_actual_smooth_into_native_open_from_exact_observations I U f FC
  have S : ContMDiff I RModel ∞ (fun z:X=>Real.sin (w z)) := Real.contDiff_sin.contMDiff.comp WD
  have C0 : ContMDiff I RModel ∞ (fun z:X=>Real.cos (w z)) := Real.contDiff_cos.contMDiff.comp WD
  intro i
  fin_cases i
  · exact T
  · exact DR
  · exact (C0.smul (N 0)).sub (S.smul (N 1))
  · exact (S.smul (N 0)).add (C0.smul (N 1))
  · exact N 2

theorem kn_actual_signed_observer_true_five_derivatives
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (x:KNSignedCollarCarrier lo hi) :
    let W:=knNativeRegularSignedObserver (radialA P x.2.1.val) P.spin ε x.2.2.val
    ∀i:Fin 5,HasDerivAt (knGenuineProductObservations (knSignedOpenRadial lo hi) i∘
      knActualSignedObserverCurve P lo hi ε eps x)
      (knActualNativeObservable W.1.1 W.1.2 W.2 i) 0 := by
  intro W i
  let w₀:=P.spin/radialA P x.2.1.val
  let n:=x.2.2.val
  have a : HasDerivAt (fun t:ℝ=>w₀*t) w₀ 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul w₀
  have S : HasDerivAt (fun t:ℝ=>Real.sin (w₀*t)) w₀ 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (w₀*0)).comp (0:ℝ) a
  have C : HasDerivAt (fun t:ℝ=>Real.cos (w₀*t)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (w₀*0)).comp (0:ℝ) a
  fin_cases i
  · exact (hasDerivAt_id (0:ℝ)).const_add x.1
  · exact (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi ε x.2.1.val x.2.1.property).2
  · change HasDerivAt (fun t:ℝ=>Real.cos (w₀*t)*n 0-Real.sin (w₀*t)*n 1) (w₀*(-n 1)) 0
    exact ((C.mul_const (n 0)).sub (S.mul_const (n 1))).congr_deriv (by ring)
  · change HasDerivAt (fun t:ℝ=>Real.sin (w₀*t)*n 0+Real.cos (w₀*t)*n 1) (w₀*n 0) 0
    exact ((S.mul_const (n 0)).add (C.mul_const (n 1))).congr_deriv (by ring)
  · change HasDerivAt (fun _:ℝ=>n 2) (w₀*0) 0
    simpa only [mul_zero] using hasDerivAt_const (0:ℝ) (n 2)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_curve_at_zero
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_jointly_smooth_in_published_atlas
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_true_five_derivatives
