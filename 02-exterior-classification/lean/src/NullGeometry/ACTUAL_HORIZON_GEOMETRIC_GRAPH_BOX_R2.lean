import TOD6_ACTUAL_OPEN_HORIZON_HOMOGENEOUS_GRAPH
import TOD6_ACTUAL_RAY_REGION_NORM_LIMIT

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

/-- One actual affine graph box, with the same original spacetime
past set, and with its compact physical chart support inside the
working region where the area distribution is tested. -/
structure ActualHorizonGraphBox (p : M) (V : Set M) where
  L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel
  b : SpaceModel → ℝ
  C : NNReal
  lip : LipschitzWith C b
  center : b 0 = 0
  rangeBound : ∃ d > 0, ∀ x, b x ∈ Icc (-d) d
  verticalTimelike : chartB (coordTensor H.g p) (extChartAt STModel p p)
    (L (eAxis 0)) (L (eAxis 0)) < 0
  outsideGerm : ∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
    (extChartAt STModel p).symm (extChartAt STModel p p+L (fluxBoxFrame 1 (by norm_num) u))
      ∈ H.outside ↔ u.1 < b u.2
  R : ℝ
  radius_pos : 0 < R
  written_box : ∀ y ∈ closedBall (0 : SpaceTimeModel) R,
    extChartAt STModel p p+L y ∈ (extChartAt STModel p).target
  past_graph : ∀ y ∈ closedBall (0 : SpaceTimeModel) R,
    (extChartAt STModel p).symm (extChartAt STModel p p+L y) ∈
      chronoPast H.g H.timeDirection H.saturatedEnd ↔ y 0 < b (nullAreaGraphProjection y)
  test_image : (fun y : SpaceTimeModel => (extChartAt STModel p).symm
    (extChartAt STModel p p+L y)) '' closedBall 0 R ⊆ V

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_open_future_horizon_graph_box
    {R : ℝ} (hU : IsOpen (H.rayRegion R)) {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    Nonempty (H.ActualHorizonGraphBox p (H.rayRegion R)) := by
  obtain ⟨L,b,C,hb,hb₀,hB,hT,hSide⟩ := H.actual_visible_future_horizon_DOC_bounded_graph hp hpI
  have hpU := H.actual_open_future_horizon_in_rayRegion R hp hpI
  obtain ⟨s,hs,hMap,hPast,hV⟩ := H.actual_horizon_past_graph_ball hpI hU hpU L b hSide
  exact ⟨⟨L,b,C,hb,hb₀,hB,hT,hSide,s,hs,hMap,hPast,hV⟩⟩

namespace ActualHorizonGraphBox
variable {H}

theorem homogeneous_weak {p : M} {V : Set M} (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) :
    ∃ r > 0, let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 r →
        (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (D.b x) j*
          fderiv ℝ D.b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (D.b x))*
          fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0 := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have hPOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  obtain ⟨d,_,hB⟩ := D.rangeBound
  exact H.actual_horizon_lower_graph_homogeneous_weak p (extChartAt STModel p p) D.L
    hPOpen.measurableSet D.radius_pos D.b D.center D.lip hB D.written_box D.past_graph D.test_image hZero

end ActualHorizonGraphBox
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_open_future_horizon_graph_box
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.homogeneous_weak
