import TOD2_REALIZATION_KN_ACTUAL_CUSTOM_NATIVE_JOINT_OBSERVER_CURVE_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY
import TOD2_REALIZATION_ACTUAL_SMOOTH_JOINT_FAMILY_VELOCITY_R2

/-! The custom physical time / radial / rotation rows are the
actual tangent of one smooth native curve. This is used to
select a common exterior observer agreeing at each real collar. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel
local instance knActualObserverCustomVelocityFourChart (U:Opens ℝ) :
    ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
local instance knActualObserverCustomVelocityWrittenChart (U:Opens ℝ) :
    ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
local instance knActualObserverCustomVelocityNativeManifold (U:Opens ℝ) :
    IsManifold STModel ∞ (KNTrueOpenProduct U):=
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNTrueOpenProduct U):=
    kn_actual_original_carrier_smooth U
  actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel

theorem kn_actual_native_custom_observer_curve_reads_every_true_first_row
    (U:Opens ℝ) (c b w:KNTrueOpenProduct U→ℝ)
    (r:ℝ×KNTrueOpenProduct U→ℝ) (R:∀p,r p∈U)
    (d:∀x:KNTrueOpenProduct U,HasDerivAt (fun t:ℝ=>r (t,x)) (b x) 0)
    (x:KNTrueOpenProduct U) (i:Fin 5) :
    let a:=fun t:ℝ=>knActualCustomNativeJointCurve U c w r R (t,x)
    let V:KNModelVelocity:=((c x,b x),fun j=>w x*actualAxisTangent x.2.2.val j)
    HasDerivAt (knGenuineProductObservations U i∘a)
      (knActualNativeObservable V.1.1 V.1.2 V.2 i) 0 := by
  intro a V
  have dω : HasDerivAt (fun t:ℝ=>t*w x) (w x) 0 := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (w x)
  have sn : HasDerivAt (fun t:ℝ=>Real.sin (t*w x)) (w x) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((0:ℝ)*w x)).comp (0:ℝ) dω
  have cs : HasDerivAt (fun t:ℝ=>Real.cos (t*w x)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((0:ℝ)*w x)).comp (0:ℝ) dω
  fin_cases i
  · change HasDerivAt (fun t:ℝ=>x.1+t*c x) (c x) 0
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (c x)).const_add x.1
  · exact d x
  · change HasDerivAt (fun t:ℝ=>Real.cos (t*w x)*x.2.2.val 0-Real.sin (t*w x)*x.2.2.val 1)
      (w x*(-x.2.2.val 1)) 0
    exact ((cs.mul_const _).sub (sn.mul_const _)).congr_deriv (by ring)
  · change HasDerivAt (fun t:ℝ=>Real.sin (t*w x)*x.2.2.val 0+Real.cos (t*w x)*x.2.2.val 1)
      (w x*x.2.2.val 0) 0
    exact ((sn.mul_const _).add (cs.mul_const _)).congr_deriv (by ring)
  · change HasDerivAt (fun _:ℝ=>x.2.2.val 2) (w x*0) 0
    simpa only [mul_zero] using hasDerivAt_const (0:ℝ) (x.2.2.val 2)

theorem kn_actual_native_custom_physical_observer_has_continuous_direction_and_exact_rows
    (U:Opens ℝ) (c b w:KNTrueOpenProduct U→ℝ)
    (r:ℝ×KNTrueOpenProduct U→ℝ) (R:∀p,r p∈U)
    (C:ContMDiff STModel RModel ∞ c) (W:ContMDiff STModel RModel ∞ w)
    (RC:ContMDiff (RModel.prod STModel) RModel ∞ r)
    (R0:∀x:KNTrueOpenProduct U,r (0,x)=x.2.1.val)
    (d:∀x:KNTrueOpenProduct U,HasDerivAt (fun t:ℝ=>r (t,x)) (b x) 0) :
    let V:=fun x:KNTrueOpenProduct U=>velocity (fun t:ℝ=>knActualCustomNativeJointCurve U c w r R (t,x)) 0
    ContinuousDirection V∧∀x:KNTrueOpenProduct U,knActualNativeOpenVelocity U x (V x)=
      ((c x,b x),fun j=>w x*actualAxisTangent x.2.2.val j) := by
  intro V
  let X:=KNTrueOpenProduct U
  let f:=knActualCustomNativeJointCurve U c w r R
  have F0 (x:X) : f (0,x)=x:=kn_actual_custom_native_joint_curve_at_zero U c w r R R0 x
  have G := kn_actual_custom_native_joint_curve_is_smooth U c w r R C W RC
  obtain ⟨Fs,Fc⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity f G F0
  refine ⟨Fc,fun x=>?_⟩
  let a:=fun t:ℝ=>f (t,x)
  let Z:KNModelVelocity:=((c x,b x),fun j=>w x*actualAxisTangent x.2.2.val j)
  let L:=knActualNativeOpenVelocity U x (V x)
  have Ad : MDifferentiableAt RModel STModel a 0 := (Fs x).contMDiffAt.mdifferentiableAt (by simp)
  have eq (i:Fin 5):knActualNativeObservable L.1.1 L.1.2 L.2 i=
      knActualNativeObservable Z.1.1 Z.1.2 Z.2 i := by
    have q : MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (a 0):=
      (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
    have di := (actual_manifold_observable_along_same_piece_has_chart_derivative
      a (knGenuineProductObservations U i) 0 Ad q).deriv
    have ex := kn_actual_native_custom_observer_curve_reads_every_true_first_row U c b w r R d x i
    have T := congrArg (fun y:X=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) y (V x))) (F0 x)
    exact (kn_actual_full_open_velocity_reads_same_observations U x (V x) i).trans (T.symm.trans (di.symm.trans ex.deriv))
  exact Prod.ext (Prod.ext (eq 0) (eq 1)) (funext fun j=>eq j.succ.succ)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_custom_observer_curve_reads_every_true_first_row
#print axioms EMClassification.KNConverse.kn_actual_native_custom_physical_observer_has_continuous_direction_and_exact_rows
