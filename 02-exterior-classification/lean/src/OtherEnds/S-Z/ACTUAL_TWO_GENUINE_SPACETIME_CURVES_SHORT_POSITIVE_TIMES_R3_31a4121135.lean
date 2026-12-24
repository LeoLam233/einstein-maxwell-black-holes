import TOD6_OTHER_END_ACTUAL_IN_ANY_ACTUAL_PHYSICAL_SPACETIME_CHART_TWO_GENUINE_CURVES_WITH_THE_SAME_START_AND_STRICTLY_FUTURE_TIMELIKE_DIFFERENCE_OF_FIRST_JETS_HAVE_REAL_CHRONOLOGICALLY_ORDERED_NEARBY_ENDPOINTS_R2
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

theorem ClassificationInput.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (u v:ℝ→M) (U V:TVec p)
    (u0:u 0=p) (v0:v 0=p) (du:MDifferentiableAt RModel STModel u 0) (dv:MDifferentiableAt RModel STModel v 0)
    (uj:HEq (velocity u 0) U) (vj:HEq (velocity v 0) V)
    (forward:FutureTimelike H.g H.timeDirection p (V-U)):
    ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),TimelikePiece H.g H.timeDirection (u t) (v t):=by
  let e:=extChartAt STModel p
  let L:=ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  let z₀:=e p
  let E:=chronologyActualFrameEncode p L z₀
  let D:=fun x:M=>fun w:TVec x=>L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x w)
  have same:E (v 0)=E (u 0):=congrArg E (v0.trans u0.symm)
  have target:z₀+L.symm (E (u 0))∈e.target:=by
    rw [show z₀+L.symm (E (u 0))=e (u 0) from chronologyActualFrame_affine_encode p L z₀ _,u0];exact mem_extChartAt_target p
  have move {x y:M}(a:TVec x)(b:TVec y)(xy:x=y)(ab:HEq a b):D x a=D y b:=by
    subst y;have eq:a=b:=eq_of_heq ab;rw [eq]
  have src₁:u 0∈e.source:=u0.symm ▸ mem_extChartAt_source p
  have src₂:v 0∈e.source:=v0.symm ▸ mem_extChartAt_source p
  have ud:HasDerivAt (E ∘ u) (D p U) 0:=by
    have h:HasDerivAt (E ∘ u) (D (u 0) (velocity u 0)) 0:=chronologyActualFrame_writtenJet u p L z₀ 0 du src₁
    rwa [move _ _ u0 uj] at h
  have vd:HasDerivAt (E ∘ v) (D p V) 0:=by
    have h:HasDerivAt (E ∘ v) (D (v 0) (velocity v 0)) 0:=chronologyActualFrame_writtenJet v p L z₀ 0 dv src₂
    rwa [move _ _ v0 vj] at h
  have eq:D p (V-U)=D p V-D p U:=by
    change L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e p (V-U))=L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e p V)-L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e p U)
    rw [(mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e p).map_sub]
    exact L.map_sub _ _
  have act:=chronologyActualFrame_physicalConeEncode H.g H.timeDirection p p L z₀ (mem_extChartAt_source p) (V-U) forward
  change let B:=chronologyActualFrameMetric H.g p L z₀ (E p);B (D p (V-U)) (D p (V-U))<0 ∧ B (D p (V-U)) (chronologyActualFrameDirection H.timeDirection p L z₀ (E p))<0 at act
  rw [eq] at act
  have hw:=H.two_true_curves_in_the_same_original_spacetime_chart_with_strictly_future_timelike_difference_of_first_jets_admit_an_actual_timelike_segment_between_their_nearby_forward_endpoints p L z₀ (E ∘ u) (E ∘ v) _ _ same target ud vd (by simpa only [comp_apply,u0] using act)
  have uh:∀ᶠ t in 𝓝[>] (0:ℝ),u t∈e.source:=du.continuousAt.continuousWithinAt ((isOpen_extChartAt_source p).mem_nhds src₁)
  have vh:∀ᶠ t in 𝓝[>] (0:ℝ),v t∈e.source:=dv.continuousAt.continuousWithinAt ((isOpen_extChartAt_source p).mem_nhds src₂)
  filter_upwards [hw,uh,vh] with t h a b
  simpa only [comp_apply,E,chronologyActualFrame_point_encode p _ L z₀ a,chronologyActualFrame_point_encode p _ L z₀ b] using h
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time
