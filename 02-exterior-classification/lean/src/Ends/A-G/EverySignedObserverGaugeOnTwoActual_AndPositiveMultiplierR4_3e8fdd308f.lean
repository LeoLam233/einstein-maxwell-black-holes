import C30RSeatEndsAffineUniqueness
import TOD6_OTHER_END_ACTUAL_C30R_GENUINE_ORDINARY_RECUT_NORMALIZATION_FOR_BOTH_DIRECTIONS_OF_THE_SAME_NATIVE_CLOCK_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Recuts in the true affine coordinate adjust both the slope and the
offset. Individual native gauges may be negative: using the positive-ratio
hypothesis here does not choose the sign of the original room's time. -/
theorem signed_gauges_at_two_measured_original_affine_points_on_the_same_physical_generator_own_their_true_relative_affine_clock_and_speed
    (H:ClassificationInput (M:=M) (S:=S))(z v w:M×SpaceTimeModel)(r t b c:ℝ)
    (hr:r∈H.originalCenteredAffineDomain z)(ht:t∈H.originalCenteredAffineDomain z)
    (v0:H.originalCenteredAffinePhase z r=v)(w0:H.originalCenteredAffinePhase z t=w)
    (bn:b≠0)(cn:c≠0)(pos:0<b/c):
    ActualAffineRead H (phaseScale b v) (phaseScale c w) ((t-r)/b,b/c):=by
  have one(q:M×SpaceTimeModel):phaseScale (1:ℝ) q=q:=Prod.ext rfl (one_smul ℝ q.2)
  obtain ⟨reach,_,flight⟩:=H.two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks
    z v w r t 1 1 hr ht zero_lt_one zero_lt_one (v0.trans (one v).symm) (w0.trans (one w).symm)
  simp only [mul_one,div_one,one] at reach flight
  obtain ⟨atb,hb⟩:=H.signed_nonzero_rescaling_of_a_native_launch_preserves_every_attained_event_with_its_correct_signed_time_and_physical_velocity v b bn (t-r) reach
  refine ⟨atb,pos,?_⟩
  rw [hb,flight]
  apply Prod.ext
  · rfl
  · change b • w.2=(b/c) • (c • w.2)
    rw [smul_smul,div_mul_cancel₀ b cn]

/-- Pull back the actual pushed state *itself*, at the two regular written
coordinates, including its true velocity. The inverse/direct change of
coordinates only uses the real isometry and never chooses a frame. -/
theorem the_written_original_stationary_phase_equality_pays_both_the_event_and_the_vector_channel_of_the_same_native_translation
    (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(p q:M)(x u y v:SpaceTimeModel)(a:ℝ)
    (xx:x∈(extChartAt STModel p).target)(yy:y∈(extChartAt STModel q).target)
    (move:H.stationaryPhase t (phaseOut p (x,u))=phaseScale a (phaseOut q (y,v))):
    H.flow.eval t ((extChartAt STModel p).symm x)∈(extChartAt STModel q).source ∧
    H.stationWrite t p q x=y ∧ fderiv ℝ (H.stationWrite t p q) x u=a • v:=by
  let z:=phaseOut p (x,u)
  have base:H.flow.eval t ((extChartAt STModel p).symm x)=(extChartAt STModel q).symm y:=congrArg Prod.fst move
  have dst:H.flow.eval t z.1∈(extChartAt STModel q).source:=base.symm ▸ (extChartAt STModel q).map_target yy
  have eq:=H.stationaryPhase_chart t p q (z:=z) ((extChartAt STModel p).map_target xx) dst
  have rwsrc:phaseIn p z=(x,u):=phaseIn_out p xx
  have scale:phaseIn q (phaseScale a (phaseOut q (y,v)))=(y,a • v):=by
    have read:=phaseIn_out q (z:=(y,v)) yy
    apply Prod.ext
    · exact (congrArg Prod.fst read : (phaseIn q (phaseOut q (y,v))).1=(y,v).1)
    · change chartForward q ((extChartAt STModel q).symm y) (a • (phaseOut q (y,v)).2)=a • v
      let K : SpaceTimeModel →L[ℝ] SpaceTimeModel := chartForward q ((extChartAt STModel q).symm y)
      have kv : K (phaseOut q (y,v)).2=v := congrArg Prod.snd read
      exact (K.map_smul a (phaseOut q (y,v)).2).trans (congrArg (fun h:SpaceTimeModel=>a • h) kv)
  rw [rwsrc,show H.stationaryPhase t z=phaseScale a (phaseOut q (y,v)) from move,scale] at eq
  exact ⟨dst,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.signed_gauges_at_two_measured_original_affine_points_on_the_same_physical_generator_own_their_true_relative_affine_clock_and_speed
#print axioms EMClassification.C30RSeatEnds.the_written_original_stationary_phase_equality_pays_both_the_event_and_the_vector_channel_of_the_same_native_translation
