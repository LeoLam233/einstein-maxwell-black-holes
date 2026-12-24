import TOD6_OTHER_END_ACTUAL_EVERY_REAL_ORDINARY_HORIZON_POINT_IS_ON_THE_TRUE_DOC_FRONTIER_WITHOUT_AN_OLD_LAMBDA_PREMISE
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem ClassificationInput.other_end_actual_any_horizon_orbit_at_a_visible_ordinary_point_has_a_true_DOC_frontier_germ
    (H : ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (x:P) (hc:ContinuousAt b x) (hvis:b x∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hF:∀ᶠ y in 𝓝 x, b y∈H.HplusClosed) : ∀ᶠ y in 𝓝 x, b y∈frontier H.outside := by
  obtain ⟨a,ha,hax⟩ := hvis
  have hO := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction a
  have hW : ∀ᶠ y in 𝓝 x, Chronological H.g H.timeDirection a (b y) :=
    hc.tendsto.eventually (hO.mem_nhds hax)
  filter_upwards [hF,hW] with y hy h
  exact H.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label
    (b y) hy ⟨a,ha,h⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_horizon_orbit_at_a_visible_ordinary_point_has_a_true_DOC_frontier_germ
