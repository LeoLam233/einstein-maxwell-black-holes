import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40

/-! The input is g itself on the true original written section.
The zero-K information needed by the rotating Cartan argument can now
be read in its native time Christoffel row, not on an auxiliary model. -/
namespace EMClassification.Tod3.Recovery
open Set Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_second_form_of_the_actual_original_section_and_its_true_unit_normal_is_lapse_times_the_time_Christoffel_slot
    (G:Cov2) (t:ℝ) (x:SpaceModel) (c:MetricConnectionAt G (restTimeWrittenSlice t x))
    (lor:(G (restTimeWrittenSlice t x)).det<0) (hp:0<(restMassPhysicalSpatialBlock G (restTimeWrittenSlice t x)).det)
    (i j:Ix3):
    let σ:=restTimeWrittenSlice t
    let y:=σ x
    let n:=restMassTrueGraphNormal G
    let N:=restMassTrueGraphLapse G
    secondCoord G σ (n∘σ) x i j=N y*christoffel G y 0 i.succ j.succ := by
  intro σ y n N
  have axis (z:SpaceModel) (i:Ix3):embeddingVelocity σ z i=eAxis i.succ:=by
    unfold embeddingVelocity
    rw [(rest_time_written_slice_hasFDerivAt t z).fderiv]
    exact rest_spatial_to_true_axes i
  have accel (a:Ix4):embeddingAcceleration G σ x i j a=christoffel G y a i.succ j.succ:=by
    unfold embeddingAcceleration
    have e:(fun z=>embeddingVelocity σ z j a)=(fun _:SpaceModel=>(eAxis j.succ) a):=
      funext (fun z=>congrArg (fun v:E=>v a) (axis z j))
    rw [e,(hasFDerivAt_const (𝕜:=ℝ) ((eAxis j.succ) a) x).fderiv,zero_apply,axis x i,axis x j]
    simp [eAxis,y]
  have raw:∀k:Ix4,writtenKillingOne G n y k=if k=0 then -N y else 0:=
    (rest_mass_true_graph_normal_really_future_and_unit G y c lor hp).2.2.2
  have low (k:Ix4):(∑a:Ix4,G y a k*n y a)=if k=0 then -N y else 0:=by
    have e:=raw k
    change chartB G y (n y) (eAxis k)=_ at e
    rw [chartB_eval] at e
    simpa [eAxis] using e
  change -(∑a:Ix4,∑k:Ix4,G y a k*n y a*embeddingAcceleration G σ x i j k)=_
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,low]
  simp [accel]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_second_form_of_the_actual_original_section_and_its_true_unit_normal_is_lapse_times_the_time_Christoffel_slot
