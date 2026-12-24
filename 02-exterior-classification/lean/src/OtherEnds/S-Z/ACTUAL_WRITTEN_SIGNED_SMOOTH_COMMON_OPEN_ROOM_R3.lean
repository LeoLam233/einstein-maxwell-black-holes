import TOD6_OTHER_END_ACTUAL_CORNER_AMBIENT_SIGNED_EXACT_FUNCTIONS

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- One open physical neighborhood simultaneously reads the original
local sign condition and lies in the same actual smooth written
neighborhood of the two defining functions. -/
theorem other_end_actual_common_open_sign_room_of_written_smooth_germs
    (p : M) (A : Set M) (f g : SpaceTimeModel → ℝ)
    (hf : ContDiffAt ℝ ∞ f (extChartAt STModel p p))
    (hg : ContDiffAt ℝ ∞ g (extChartAt STModel p p))
    (hS : ∀ᶠ q in 𝓝 p, q ∈ A ↔
      0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (extChartAt STModel p).source ∧
      ContinuousOn f (extChartAt STModel p '' U) ∧ ContinuousOn g (extChartAt STModel p '' U) ∧
      (∀ z ∈ extChartAt STModel p '' U, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) ∧
      ∀ q ∈ U, q ∈ A ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q) := by
  let e := extChartAt STModel p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have he : ContinuousAt e p := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  have hDiff : ∀ᶠ z in 𝓝 (e p), DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := by
    filter_upwards [(hf.of_le (by simp : (1:WithTop ENat) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1:WithTop ENat) ≤ ∞)).eventually (by simp)] with z hA hB
    exact ⟨hA.differentiableAt (by simp),hB.differentiableAt (by simp)⟩
  have hN : {q : M | q ∈ e.source ∧
      (DifferentiableAt ℝ f (e q) ∧ DifferentiableAt ℝ g (e q)) ∧
      (q ∈ A ↔ 0 < f (e q) ∧ 0 < g (e q))} ∈ 𝓝 p := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hp,he.tendsto.eventually hDiff,hS] with q hq h1 h2
    exact ⟨hq,h1,h2⟩
  obtain ⟨U,hU,hO,hpU⟩ := mem_nhds_iff.mp hN
  have hD (z : SpaceTimeModel) (hz : z ∈ e '' U) :
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact (hU hq).2.1
  exact ⟨U,hO,hpU,fun _ h => (hU h).1,
    fun z hz => (hD z hz).1.continuousAt.continuousWithinAt,
    fun z hz => (hD z hz).2.continuousAt.continuousWithinAt,hD,
    fun _ h => (hU h).2.2⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_common_open_sign_room_of_written_smooth_germs