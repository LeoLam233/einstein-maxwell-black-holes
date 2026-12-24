import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_ACTUAL_HORIZON_SMOOTH_LOWER_GRAPH_NULL_R2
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


namespace ActualHorizonGraphBox
variable {H}

theorem null_of_smooth_on {p : M} {V : Set M} (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0)
    {O : Set SpaceModel} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hb : ContDiffOn ℝ ∞ D.b O) :
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      let y := fluxBoxFrame 1 (by norm_num) (D.b x,x)
      let q := chartGradient G (horizonActualGraphDefining D.b) y
      chartB G y q q = 0 := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have hPOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  obtain ⟨d,_,hB⟩ := D.rangeBound
  exact H.actual_horizon_smooth_lower_graph_null p (extChartAt STModel p p) D.L
    hPOpen.measurableSet D.radius_pos D.b D.center D.lip hB hO hO₀ hb
    D.written_box D.past_graph D.test_image hZero

end ActualHorizonGraphBox
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.null_of_smooth_on
