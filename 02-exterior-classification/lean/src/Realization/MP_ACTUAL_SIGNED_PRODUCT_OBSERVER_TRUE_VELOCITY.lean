import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_OBSERVER_RADIAL_CURVE_R3
import TOD2_REALIZATION_ACTUAL_SMOOTH_JOINT_FAMILY_VELOCITY_R2

/-! The original actual signed MP observer is a true tangent vector:
a smooth curve in the physical product gives its exact original
clock, inward/outward radial and zero angular rows. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "E" => SpaceTimeModel
local notation "V" => KNModelVelocity

def mpActualNativeSignedObserverCurve (lo hi ε C:ℝ) (eps:ε^2=1)
    (x:KNTrueOpenProduct (knSignedOpenRadial lo hi)) (t:ℝ) :
    KNTrueOpenProduct (knSignedOpenRadial lo hi) :=
  (x.1+C*t,⟨knActualSignedObserverRadius lo hi ε x.2.1.val t,
    kn_actual_signed_observer_radius_remains_in_exact_original_open_band
      lo hi ε x.2.1.val t x.2.1.property eps⟩,x.2.2)

theorem mp_actual_native_signed_observer_curve_at_zero
    (lo hi ε C:ℝ) (eps:ε^2=1) (x:KNTrueOpenProduct (knSignedOpenRadial lo hi)) :
    mpActualNativeSignedObserverCurve lo hi ε C eps x 0=x := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · simp [mpActualNativeSignedObserverCurve]
  · exact (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi ε x.2.1.val x.2.1.property).1

theorem mp_actual_native_signed_observer_curve_jointly_smooth
    (lo hi ε C:ℝ) (eps:ε^2=1) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×X=>mpActualNativeSignedObserverCurve lo hi ε C eps z.2 z.1) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let I:=RModel.prod STModel
  let f:=fun z:ℝ×X=>mpActualNativeSignedObserverCurve lo hi ε C eps z.2 z.1
  change ContMDiff I STModel ∞ f
  have obs (j:Fin 5):ContMDiff I RModel ∞ (fun z:ℝ×X=>knGenuineProductObservations U j z.2) :=
    (kn_actual_open_product_observations_smooth_in_same_atlas U j).comp contMDiff_snd
  let r:=fun z:ℝ×X=>z.2.2.1.val
  let dr:=fun z:ℝ×X=>knActualSignedObserverRadius lo hi ε (r z) z.1
  have R : ContMDiff I RModel ∞ r := obs 1
  have DR : ContMDiff I RModel ∞ dr := by
    intro z
    exact ((kn_actual_signed_observer_radius_is_jointly_smooth_inside_original_band
      lo hi ε (r z) z.1 z.2.2.1.property).contMDiffAt).comp z ((R.prodMk_space contMDiff_fst).contMDiffAt)
  have N : Continuous (fun z:ℝ×X=>z.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have T : ContMDiff I RModel ∞ (fun z:ℝ×X=>z.2.1+C*z.1) :=
    (obs 0).add (contMDiff_const.mul contMDiff_fst)
  have FC : Continuous f := T.continuous.prodMk ((DR.continuous.subtype_mk _).prodMk N)
  apply kn_actual_smooth_into_native_open_from_exact_observations I U f FC
  intro j
  refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun a=>?_) l) j
  · exact T
  · exact DR
  · exact obs a.succ.succ

theorem mp_actual_native_signed_observer_true_five_derivatives
    (lo hi ε C:ℝ) (eps:ε^2=1) (x:KNTrueOpenProduct (knSignedOpenRadial lo hi)) :
    ∀j:Fin 5,HasDerivAt (knGenuineProductObservations (knSignedOpenRadial lo hi) j∘
      mpActualNativeSignedObserverCurve lo hi ε C eps x)
      (knActualNativeObservable C (-ε) 0 j) 0 := by
  intro j
  refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun a=>?_) l) j
  · change HasDerivAt (fun t:ℝ=>x.1+C*t) C 0
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul C).const_add x.1
  · exact (kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
      lo hi ε x.2.1.val x.2.1.property).2
  · change HasDerivAt (fun _:ℝ=>x.2.2.val a) 0 0
    exact hasDerivAt_const 0 _

def mpActualNativeSignedObserver (lo hi ε C:ℝ) (eps:ε^2=1)
    [ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi))]
    (x:KNTrueOpenProduct (knSignedOpenRadial lo hi)) : TVec x :=
  velocity (mpActualNativeSignedObserverCurve lo hi ε C eps x) 0

theorem mp_actual_native_signed_observer_actual_continuous_and_exact
    (lo hi ε C:ℝ) (eps:ε^2=1) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContinuousDirection (mpActualNativeSignedObserver lo hi ε C eps)∧
      ∀x:X,knActualNativeOpenVelocity U x (mpActualNativeSignedObserver lo hi ε C eps x)=(((C,-ε),0):V) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let φ:=fun z:ℝ×X=>mpActualNativeSignedObserverCurve lo hi ε C eps z.2 z.1
  have φS : ContMDiff (RModel.prod STModel) STModel ∞ φ :=
    mp_actual_native_signed_observer_curve_jointly_smooth lo hi ε C eps
  obtain ⟨Fs,VC⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity φ φS
    (mp_actual_native_signed_observer_curve_at_zero lo hi ε C eps)
  refine ⟨VC,fun x=>?_⟩
  let a:=mpActualNativeSignedObserverCurve lo hi ε C eps x
  let W:=knActualNativeOpenVelocity U x (mpActualNativeSignedObserver lo hi ε C eps x)
  have a0:a 0=x:=mp_actual_native_signed_observer_curve_at_zero lo hi ε C eps x
  have H (j:Fin 5) :
      knActualNativeObservable W.1.1 W.1.2 W.2 j=knActualNativeObservable C (-ε) 0 j := by
    have D:MDifferentiableAt STModel RModel (knGenuineProductObservations U j) (a 0) :=
      (kn_actual_open_product_observations_smooth_in_same_atlas U j).contMDiffAt.mdifferentiableAt (by simp)
    have D₀ : MDifferentiableAt RModel STModel a 0 :=(Fs x).contMDiffAt.mdifferentiableAt (by simp)
    have h := (actual_manifold_observable_along_same_piece_has_chart_derivative a
      (knGenuineProductObservations U j) 0 D₀ D).deriv
    have d := (mp_actual_native_signed_observer_true_five_derivatives lo hi ε C eps x j).deriv
    have T : (show ℝ from mfderiv STModel RModel (knGenuineProductObservations U j) (a 0) (velocity a 0))=
        (show ℝ from mfderiv STModel RModel (knGenuineProductObservations U j) x
          (mpActualNativeSignedObserver lo hi ε C eps x)) := by
      exact congrArg (fun z:X=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U j) z
        (mpActualNativeSignedObserver lo hi ε C eps x))) a0
    exact (kn_actual_full_open_velocity_reads_same_observations U x
      (mpActualNativeSignedObserver lo hi ε C eps x) j).trans (T.symm.trans (h.symm.trans d))
  exact Prod.ext (Prod.ext (H 0) (H 1)) (funext (fun j=>H j.succ.succ))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_signed_observer_curve_at_zero
#print axioms EMClassification.MPCenters.mp_actual_native_signed_observer_actual_continuous_and_exact
