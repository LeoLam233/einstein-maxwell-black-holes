import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_ACTUAL_HORIZON_ORIENTED_GRAPH_BOX

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

set_option maxHeartbeats 2100000 in
/-- The original visible ordinary horizon has one *same*
oriented smooth physical lower graph box. The area equation
is tested on that very oriented box in its own original ray
region, not on a second independently chosen graph. -/
theorem ClassificationInput.actualS1_ordinary_future_same_smooth_horizon_box_keeps_its_original_future_vertical
    (H : ClassificationInput (M:=M) (S:=S))
    {p : M} (hp : p∈H.HplusClosed)
    (hpI : p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V : Set M, IsOpen V ∧ p∈V ∧
      ∃ D : H.ActualHorizonGraphBox p V, D.OriginalSmoothPhysicalHorizon ∧
        FutureTimelike H.g H.timeDirection p (chartBackward p p (D.L (eAxis 0))) := by
  obtain ⟨R,hR,hU⟩ := H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end.exists
  obtain ⟨D,DF⟩ := H.actual_open_future_horizon_oriented_graph_box hU hp hpI
  let e : SpaceModel := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖=1 := by simp only [e,PiLp.norm_single,Real.norm_eq_abs,abs_one]
  let xFar : SpaceModel := (|H.R|+1)•e
  have hFar : H.R<‖xFar‖ := by
    have hpos : 0 < |H.R| + 1 := by positivity
    have hle := le_abs_self H.R
    dsimp only [xFar]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,he,mul_one]
    linarith
  let x₀ : H.outside := (H.actualTailCut ⟨xFar,hFar⟩).val
  let a₀ : ActualEndUnitSphere := ⟨e,by
    rwa [ActualEndUnitSphere,Metric.mem_sphere,dist_zero_right]⟩
  refine ⟨H.rayRegion R,hU,H.actual_open_future_horizon_in_rayRegion R hp hpI,D,?_,DF⟩
  apply D.original_horizon_physical_rigidity_of_its_own_zero_box
  intro φ hφ hK hS
  exact H.actualNullAreaDistribution_zero_on_open_ray_region (x₀:=x₀) xFar hFar
    (hR:=hR.far) hR a₀ hU hφ hK hS

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_ordinary_future_same_smooth_horizon_box_keeps_its_original_future_vertical
