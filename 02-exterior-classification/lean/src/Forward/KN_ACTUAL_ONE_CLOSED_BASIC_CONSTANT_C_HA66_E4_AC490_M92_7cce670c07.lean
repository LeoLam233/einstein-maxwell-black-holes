import integration_tod3.StationaryActualPrescribedPrimitive
import integration_tod3.RecoveryActualSZeroStationaryInverse
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric
namespace EMClassification.Tod3.Recovery
open Set Filter StationaryRicci StationaryTransform StationaryRotation KNConverse ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_one_real_normalized_stationary_local_primitive_can_take_any_prescribed_admissible_fiber_value_at_a_single_event_without_a_spatial_curl_condition_on_that_covector
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er:SpaceTimeModel→ℂ) (K:SpaceTimeModel→Two) (room:ActualErnstPrimitiveBox Ω g Er K)
    (y:SpaceTimeModel) (hy:y∈Ω) (p:V4) (time:p 0=1-registeredAngleD (originalU Er) (Real.pi/2) y):
    ∃W:CanonicalRotationPrimitive Ω (originalU Er) K,W.angle (Real.pi/2) y=p ∧
      ∀z∈Ω,dOne (dChartOne (fun x=>realToComplexSlot (W.angle (Real.pi/2) x)) z)=registeredPrimitiveTheta (originalU Er) K 0 z:=by
  let U:=originalU Er
  let t:=Real.pi/2
  obtain ⟨W⟩:=actual_create_canonical_primitive Ω g Er K room
  let v:SpaceTimeModel→V4:=fun _ i=>p i-W.angle t y i
  have normal:∀z∈Ω,v z 0=0:=by
    intro z _
    change p 0-W.angle t y 0=0
    rw [(actual_canonical_primitive_reads Ω U K room.isOpen W y hy).1 t,time,sub_self]
  have closed:∀z∈Ω,dOne (dChartOne (fun b=>realToComplexSlot (v b)) z)=0:=by
    intro z _
    funext i j
    simp [dOne,dChartOne,dSlot,realToComplexSlot,v]
  obtain ⟨V,fit⟩:=actual_primitive_fits_closed_basic_shift Ω U K room.isOpen W 0 v (fun _=>contDiffOn_const) (fun _ _ _ _ _=>rfl) normal closed
  have tm:Real.cos t=0:=Real.cos_pi_div_two
  have param(A:CanonicalRotationPrimitive Ω U K):A.angle t y=A.parameter y 0:=by
    change A.parameter y (Real.cos t)=A.parameter y 0
    rw [tm]
  refine ⟨V,?_,?_⟩
  · funext i
    change V.angle t y i=p i
    rw [param V,fit]
    change W.parameter y 0 i+((1-(0:ℝ))/(1-0))*(p i-W.angle t y i)=p i
    rw [param W];ring
  · intro z hz
    simpa only [tm] using (actual_canonical_primitive_reads Ω U K room.isOpen V z hz).2.2.2.2.1 t

theorem kn_actual_the_horizontal_covector_of_the_given_raw_metric_and_normalized_clock_at_any_event_is_the_value_of_a_true_smooth_EM_primitive_with_all_real_spatial_curl_rows
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er:SpaceTimeModel→ℂ) (K:SpaceTimeModel→Two) (room:ActualErnstPrimitiveBox Ω g Er K)
    (y:SpaceTimeModel) (hy:y∈Ω):
    let U:=originalU Er
    let d:=registeredAngleD U (Real.pi/2)
    ∃W:CanonicalRotationPrimitive Ω U K,W.angle (Real.pi/2) y=actualRecoveryNativeGaugeFromOldMetric g d y ∧
      ∀z∈Ω,dOne (dChartOne (fun x=>realToComplexSlot (W.angle (Real.pi/2) x)) z)=registeredPrimitiveTheta U K 0 z:=by
  intro U d
  exact kn_actual_one_real_normalized_stationary_local_primitive_can_take_any_prescribed_admissible_fiber_value_at_a_single_event_without_a_spatial_curl_condition_on_that_covector Ω g Er K room y hy _ rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_horizontal_covector_of_the_given_raw_metric_and_normalized_clock_at_any_event_is_the_value_of_a_true_smooth_EM_primitive_with_all_real_spatial_curl_rows
