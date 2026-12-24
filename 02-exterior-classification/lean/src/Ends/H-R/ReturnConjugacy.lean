import C30RSeatEndsPeriodicFrame
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem compose_scales (z:M×SpaceTimeModel)(a c:ℝ):phaseScale a (phaseScale c z)=phaseScale (a*c) z:=Prod.ext rfl (smul_smul a c z.2)
private theorem invert_scale {c:ℝ}(hc:c≠0):Injective (phaseScale (M:=M) c) := by
  intro v w eq
  have e:=congrArg (phaseScale c⁻¹) eq
  rw [compose_scales,compose_scales,inv_mul_cancel₀ hc] at e
  have one (z:M×SpaceTimeModel):phaseScale 1 z=z:=Prod.ext rfl (one_smul ℝ z.2)
  simpa only [one] using e

/-- Return multipliers are the same at EVERY point of the stationary orbit
and for any independent positive normalization of the original null phase. -/
theorem physical_return_multipliers_are_invariant_under_actual_stationary_transport_and_positive_normalization
    (H:ClassificationInput (M:=M) (S:=S))(z w:M×SpaceTimeModel)(h c:ℝ)(cp:0<c)
    (same:H.stationaryPhase h z=phaseScale c w)(s a:ℝ):
    H.stationaryPhase s w=phaseScale a w ↔ H.stationaryPhase s z=phaseScale a z := by
  obtain ⟨group,linear,id0⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have inj:Injective (H.stationaryPhase h):=by
    intro x y e
    have q:=congrArg (H.stationaryPhase (-h)) e
    simpa only [group,neg_add_cancel,id0] using q
  have left:H.stationaryPhase h (H.stationaryPhase s z)=phaseScale c (H.stationaryPhase s w):=by
    rw [group,add_comm,←group,same,linear]
  have right:H.stationaryPhase h (phaseScale a z)=phaseScale c (phaseScale a w):=by
    rw [linear,same,compose_scales,compose_scales,mul_comm]
  exact ((invert_scale cp.ne').eq_iff.symm.trans (show
    phaseScale c (H.stationaryPhase s w)=phaseScale c (phaseScale a w) ↔
    H.stationaryPhase h (H.stationaryPhase s z)=H.stationaryPhase h (phaseScale a z) by rw [left,right])).trans inj.eq_iff

theorem every_independently_marked_transported_actual_bifurcation_axis_has_the_same_angular_period_multiplier
    {H:ClassificationInput (M:=M) (S:=S)}{o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o)(h:ℝ){p:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (atp:H.actualSeparatedStationaryHomeomorph h o=p)(B:H.ActualDoubleAxisMark p)(b:Bool)(s a:ℝ):
    H.stationaryPhase s (B.phase b)=phaseScale a (B.phase b) ↔ H.stationaryPhase s (A.phase b)=phaseScale a (A.phase b):=by
  subst p
  obtain ⟨c,cp,actual⟩:=(ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label o h b A B).1
  exact physical_return_multipliers_are_invariant_under_actual_stationary_transport_and_positive_normalization H _ _ h c cp actual s a
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.physical_return_multipliers_are_invariant_under_actual_stationary_transport_and_positive_normalization
#print axioms EMClassification.C30RSeatEnds.every_independently_marked_transported_actual_bifurcation_axis_has_the_same_angular_period_multiplier
