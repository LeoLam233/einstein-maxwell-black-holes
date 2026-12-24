import TOD6_ACTUAL_NULL_AREA_DISTRIBUTION_ZERO
import TOD6_ACTUAL_HORIZON_LOWER_GRAPH_HOMOGENEOUS
import TOD6_ACTUAL_VISIBLE_HORIZON_BOUNDED_GRAPH
import TOD6_ACTUAL_OPEN_HORIZON_IN_RAYS
import TOD6_ACTUAL_HORIZON_PAST_GRAPH_BALL_R4

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_open_future_horizon_homogeneous_graph
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let e := extChartAt STModel p
    let z := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∃ b : SpaceModel → ℝ, ∃ C : NNReal, LipschitzWith C b ∧ b 0 = 0 ∧
    chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 ∧
    (∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
      e.symm (z+L (fluxBoxFrame 1 (by norm_num) u)) ∈ H.outside ↔ u.1 < b u.2) ∧
    ∃ r > 0, let G := nullFluxBoxMetric (coordTensor H.g p) z L
      ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 r →
        (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
          fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
          fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0 := by
  dsimp only
  let z := extChartAt STModel p p
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have hPOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  have hpU := H.actual_open_future_horizon_in_rayRegion R hp hpI
  obtain ⟨L,b,C,hb,hb₀,⟨d,_,hB⟩,hT,hSide⟩ :=
    H.actual_visible_future_horizon_DOC_bounded_graph hp hpI
  obtain ⟨r,hr,hMap,hPast,hV⟩ := H.actual_horizon_past_graph_ball hpI hU hpU L b hSide
  refine ⟨L,b,C,hb,hb₀,hT,hSide,?_⟩
  exact H.actual_horizon_lower_graph_homogeneous_weak p z L hPOpen.measurableSet hr b hb₀ hb hB
    hMap hPast hV (fun φ hφ hK hS =>
      H.actualNullAreaDistribution_zero_on_open_ray_region (x₀:=x₀) xFar hFar (hR:=hR)
        hs a₀ hU hφ hK hS)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_open_future_horizon_homogeneous_graph
