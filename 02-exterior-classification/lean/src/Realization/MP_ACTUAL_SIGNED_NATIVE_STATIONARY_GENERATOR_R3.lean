import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_STATIONARY_TRANSLATION_R4
import TOD2_REALIZATION_ACTUAL_SMOOTH_JOINT_FAMILY_VELOCITY_R2

/-! The actual stationary generator on each native signed MP
product is the true complete time-translation velocity. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity

def mpActualNativeStationaryGenerator (U:Opens ℝ) [ChartedSpace E (KNTrueOpenProduct U)]
    (x:KNTrueOpenProduct U) : TVec x :=
  velocity (fun t=>knActualNativeOpenTimeTranslation U t x) 0

theorem mp_actual_native_T_is_continuous_and_has_same_true_time_column (U:Opens ℝ) :
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContinuousDirection (mpActualNativeStationaryGenerator U) ∧
    ∀x:X,knActualNativeOpenVelocity U x (mpActualNativeStationaryGenerator U x)=(((1,0),0):W) := by
  intro X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let φ:=fun z:ℝ×X=>knActualNativeOpenTimeTranslation U z.1 z.2
  have Z (x:X):φ (0,x)=x:=Prod.ext (add_zero _) rfl
  have C : ContMDiff (RModel.prod STModel) STModel ∞ φ:=kn_actual_native_open_time_translation_is_jointly_smooth U
  obtain ⟨S,D⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity φ C Z
  refine ⟨D,fun x=>?_⟩
  let f:=fun t=>knActualNativeOpenTimeTranslation U t x
  let V:=mpActualNativeStationaryGenerator U x
  let w:=knActualNativeOpenVelocity U x V
  have df : MDifferentiableAt RModel STModel f 0:=(S x).contMDiffAt.mdifferentiableAt (by simp)
  have fz:f 0=x:=Z x
  have h (j:Fin 5):knActualNativeObservable w.1.1 w.1.2 w.2 j=if j=0 then 1 else 0 := by
    let a:=knGenuineProductObservations U j
    have A : MDifferentiableAt STModel RModel a (f 0):=
      (kn_actual_open_product_observations_smooth_in_same_atlas U j).contMDiffAt.mdifferentiableAt (by simp)
    have fw:= (actual_manifold_observable_along_same_piece_has_chart_derivative f a 0 df A).deriv
    have bb : HasDerivAt (a∘f) (if j=0 then 1 else 0) 0 := by
      have eq : (a∘f)=(fun t:ℝ=>a x+(if j=0 then t else 0)):=
        funext fun t=>kn_actual_native_open_time_translation_observables U t x j
      rw [eq]
      by_cases J:j=0
      · simpa only [J,ite_true,id_eq] using (hasDerivAt_id (0:ℝ)).const_add (a x)
      · simpa only [J,ite_false,add_zero] using (hasDerivAt_const (0:ℝ) (a x))
    have p : (show ℝ from mfderiv STModel RModel a (f 0) (velocity f 0))=
        (show ℝ from mfderiv STModel RModel a x V) :=
      congrArg (fun y:X=>(show ℝ from mfderiv STModel RModel a y V)) fz
    exact (kn_actual_full_open_velocity_reads_same_observations U x V j).trans (p.symm.trans (fw.symm.trans bb.deriv))
  refine Prod.ext (Prod.ext (h 0) (h 1)) (funext fun j=>?_)
  have H := h j.succ.succ
  change w.2 j = (if j.succ.succ=(0:Fin 5) then 1 else 0) at H
  rw [ite_eq_right (Fin.succ_ne_zero _)] at H
  exact H

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_T_is_continuous_and_has_same_true_time_column
