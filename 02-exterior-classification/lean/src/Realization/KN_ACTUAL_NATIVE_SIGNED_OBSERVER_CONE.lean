import TOD2_REALIZATION_KN_ACTUAL_SIGNED_OBSERVER_TRUE_CURVE_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY

/-! A real smooth future direction, genuine Maxwell/metric atlas
and dual clock on each signed native collar. These are uses of the
same observer curve through the physical root. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation "E" => SpaceTimeModel

def knActualNativeSignedObserver (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1)
    [ChartedSpace E (KNSignedCollarCarrier lo hi)] (x:KNSignedCollarCarrier lo hi) : TVec x :=
  velocity (knActualSignedObserverCurve P lo hi ε eps x) 0

theorem kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (lo0:0≤lo)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial lo hi
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let V:=knActualNativeSignedObserver P lo hi ε eps
    let g:=knActualNativeSignedMetric P U ε
    ContinuousDirection V∧LorentzSignature g∧
      ∀x:KNSignedCollarCarrier lo hi,
        knActualNativeOpenVelocity U x (V x)=
          knNativeRegularSignedObserver (radialA P x.2.1.val) P.spin ε x.2.2.val ∧
        g x (V x) (V x)<0 ∧
        ∀u:TVec x,u≠0→g x u u≤0→
          (g x u (V x)<0↔0<knNativeSignedClock ε (knActualNativeOpenVelocity U x u)) := by
  let U:=knSignedOpenRadial lo hi
  let C:=KNSignedCollarCarrier lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ (KNSignedCollarCarrier lo hi):=kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold STModel ∞ (KNSignedCollarCarrier lo hi):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let V:=knActualNativeSignedObserver P lo hi ε eps
  let g:=knActualNativeSignedMetric P U ε
  change ContinuousDirection V∧LorentzSignature g∧_
  let φ:=fun z:ℝ×C=>knActualSignedObserverCurve P lo hi ε eps z.2 z.1
  have φC : ContMDiff (RModel.prod STModel) STModel ∞ φ :=
    kn_actual_signed_observer_jointly_smooth_in_published_atlas P lo hi ε eps lo0
  have ⟨Fs,VC⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity φ φC
    (kn_actual_signed_observer_curve_at_zero P lo hi ε eps)
  have slot (x:C) :
      knActualNativeOpenVelocity U x (V x)=
        knNativeRegularSignedObserver (radialA P x.2.1.val) P.spin ε x.2.2.val := by
    let W:=knNativeRegularSignedObserver (radialA P x.2.1.val) P.spin ε x.2.2.val
    let J:=knActualNativeOpenVelocity U x (V x)
    let a:=knActualSignedObserverCurve P lo hi ε eps x
    have a0:a 0=x:=kn_actual_signed_observer_curve_at_zero P lo hi ε eps x
    have R (i:Fin 5) : knActualNativeObservable J.1.1 J.1.2 J.2 i=
        knActualNativeObservable W.1.1 W.1.2 W.2 i := by
      have C0 : MDifferentiableAt RModel STModel a 0 :=
        (Fs x).contMDiffAt.mdifferentiableAt (by simp)
      have D:MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (a 0) :=
        (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
      have Q:=(actual_manifold_observable_along_same_piece_has_chart_derivative
        a (knGenuineProductObservations U i) 0 C0 D).deriv
      have H:=(kn_actual_signed_observer_true_five_derivatives P lo hi ε eps x i).deriv
      have T : (show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) (a 0) (velocity a 0))=
          (show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) x (V x)) := by
        exact congrArg (fun z:C=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) z (V x))) a0
      exact (kn_actual_full_open_velocity_reads_same_observations U x (V x) i).trans
        (T.symm.trans (Q.symm.trans H))
    exact Prod.ext (Prod.ext (R 0) (R 1)) (funext (fun i=>R i.succ.succ))
  have Cone (x:C) := by
    let r:=x.2.1.val
    let n:=x.2.2.val
    have N:actualSphereSquare n=1 := by
      simpa only [n,actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
    have r0:0<r:=lo0.trans_lt x.2.1.property.1
    have A0:0<radialA P r:=by unfold radialA;positivity
    have S0 : 0<wholeSphereSigma (radialA P r) P.spin n := by
      have X : wholeSphereSigma (radialA P r) P.spin n=r^2+P.spin^2*(n 2)^2 := by
        unfold wholeSphereSigma radialA
        ring
      rw [X]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (by positivity)
    obtain ⟨b₀,b₁⟩:=B r x.2.1.property
    exact kn_actual_signed_original_tangent_has_whole_time_orientation_and_signature
      (radialA P r) P.spin (radialDelta P r) ε n A0 S0 N eps b₀ b₁
      (knActualNativeOpenVelocity U x) (kn_actual_original_native_open_velocity_injective_on_its_true_tangent U x)
      (V x) (slot x)
  exact ⟨VC,fun x=>(Cone x).2.1,fun x=>⟨slot x,(Cone x).1,(Cone x).2.2⟩⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone
