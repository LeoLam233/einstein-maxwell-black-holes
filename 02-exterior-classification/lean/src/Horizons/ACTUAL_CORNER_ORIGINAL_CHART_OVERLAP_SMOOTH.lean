import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_OBSERVER_SUPPLY

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The genuine transition of two original charts is smooth on the
whole actual overlap one needs to differentiate the first-jet law. -/
theorem ClassificationInput.actual_rechart_smooth_on_original_overlap
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M) {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : (extChartAt STModel p).symm z ∈ (extChartAt STModel q).source) :
    ContDiffAt ℝ ∞ (H.rechart p q) z := by
  have h := H.horizon_generator_rechart_contDiffAt_infty p q (v:=(z,0)) hp hq
  have hP : ContDiffAt ℝ ∞ (fun x : SpaceTimeModel => (x,(0:SpaceTimeModel))) z :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (h.comp z hP).fst

theorem ClassificationInput.actual_rechart_overlap_germ_around_original_point
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M) {x : M}
    (hp : x ∈ (extChartAt STModel p).source) (hq : x ∈ (extChartAt STModel q).source) :
    ∀ᶠ z in 𝓝 (extChartAt STModel p x), z ∈ (extChartAt STModel p).target ∧
      (extChartAt STModel p).symm z ∈ (extChartAt STModel q).source ∧
      ContDiffAt ℝ ∞ (H.rechart p q) z := by
  let e := extChartAt STModel p
  have hz : e x ∈ e.target := e.map_source hp
  have hC : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hq' : e.symm (e x) ∈ (extChartAt STModel q).source := by
    rw [e.left_inv hp]
    exact hq
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hz,
    hC.eventually ((isOpen_extChartAt_source q).eventually_mem hq')] with z hy hqy
  exact ⟨hy,hqy,H.actual_rechart_smooth_on_original_overlap p q hy hqy⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_rechart_smooth_on_original_overlap
#print axioms EMClassification.ClassificationInput.actual_rechart_overlap_germ_around_original_point
