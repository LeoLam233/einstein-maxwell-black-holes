import TOD6_OTHER_END_ACTUAL_TWO_STRICT_INWARD_FIRST_DERIVATIVES_OF_A_SINGLE_TRUE_CURVE_PUT_IT_INSIDE_BOTH_OF_THE_SAME_PHYSICAL_WALL_INEQUALITIES_THROUGHOUT_A_POSITIVE_PUNCTURED_TIME_INTERVAL
import TOD6_OTHER_END_ACTUAL_EVERY_POSITIVE_COMBINATION_OF_THE_TRUE_OUTGOING_FUTURE_AND_PAST_GENERATORS_AT_A_SELECTED_CORNER_STRICTLY_ENTERS_EACH_OF_THE_TWO_INEQUALITIES_OF_THAT_SAME_LABELLED_EXTERIOR_WEDGE
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.OriginalOneSideCornerJetBox.every_genuine_physical_curve_with_positive_span_of_its_two_true_outgoing_initial_axes_enters_the_same_selected_exterior_label_for_every_sufficiently_short_positive_time
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (side:Set M)
    (own:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let G:=coordTensor H.g p
    let e:=extChartAt STModel p
    let z:=e p
    let n:=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let h:=originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let k:= -chartGradient G h z
    let l:= chartGradient G n z
    ∀a b:ℝ,0<a→0<b→∀u:ℝ→M,u 0=p→MDifferentiableAt RModel STModel u 0→
      HEq (velocity u 0) (chartBackward p p (a • k+b • l))→∀ᶠ t in 𝓝[>] (0:ℝ),u t∈side:=by
  intro G e z n h k l a b ap bp u u0 du eq
  let w:=a • k+b • l
  let f:=fun t:ℝ=>D.frame.symm (e (u t)-z)
  have j0:f 0=0:=by change D.frame.symm (e (u 0)-e p)=0;rw [u0,sub_self,map_zero]
  have ep:p∈e.source:=mem_extChartAt_source p
  have transported {v₁ v₂:M}(x:TVec v₁)(y:TVec v₂)(v12:v₁=v₂)(eq:HEq x y):chartForward p v₁ x=chartForward p v₂ y:=by
    subst v₂;rw [eq_of_heq eq]
  have actual:chartForward p (u 0) (velocity u 0)=w:=
    (transported _ _ u0 eq).trans (chartForward_backward p p ep w)
  have ambient:HasDerivAt (e ∘ u) w 0:=actual ▸ (chronologyActualForwardChartJet u p 0 du (u0.symm ▸ ep)).1
  have fv:HasDerivAt f (D.frame.symm w) 0:=D.frame.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (ambient.sub_const z)
  obtain ⟨⟨hs,_⟩,⟨ls,_⟩⟩:=D.same_box_center_continuations_have_original_first_jet
  have point:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have tt:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have h0:D.upperSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using point.1.symm
  have l0:D.lowerSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using point.2.symm
  obtain ⟨intoLow,intoHigh⟩:=D.every_strictly_positive_combination_of_the_two_actual_outgoing_generators_points_into_both_individual_defining_inequalities_of_the_same_original_selected_wedge future a b ap bp
  have positive:=a_genuine_curve_with_strictly_inward_differential_for_each_of_two_physical_wall_heights_enters_the_selected_open_wedge_of_those_very_walls_for_all_short_positive_times D.lowerSpatialContinuation D.upperSpatialContinuation f (D.frame.symm w) l0 h0 j0 (ls.differentiableAt (by simp)) (hs.differentiableAt (by simp)) fv intoLow intoHigh
  have ut:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 p):=by
    have ev:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)):=du.continuousAt.continuousWithinAt
    rw [u0] at ev;exact ev
  filter_upwards [ut.eventually own,positive] with t q eq
  exact q.mpr eq
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.every_genuine_physical_curve_with_positive_span_of_its_two_true_outgoing_initial_axes_enters_the_same_selected_exterior_label_for_every_sufficiently_short_positive_time
