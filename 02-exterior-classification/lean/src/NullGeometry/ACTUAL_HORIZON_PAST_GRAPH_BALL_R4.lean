import TOD6_ACTUAL_HORIZON_PAST_GRAPH_GERM_R4
import TOD6_ACTUAL_LIMIT_DISTRIBUTION_CAP

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- One closed actual affine ball lies in both the distribution
locality patch and the fully written chronological-past graph. -/
theorem actual_horizon_past_graph_ball
    {p : M} (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    {V : Set M} (hV : IsOpen V) (hpV : p ∈ V)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ) :
    let e := extChartAt STModel p
    let z := e p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    (∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
      X (fluxBoxFrame 1 (by norm_num) u) ∈ H.outside ↔ u.1 < b u.2) →
    ∃ R > 0, let K := closedBall (0 : SpaceTimeModel) R
      (∀ y ∈ K, F y ∈ e.target) ∧
      (∀ y ∈ K, X y ∈ chronoPast H.g H.timeDirection H.saturatedEnd ↔
        y 0 < b (nullAreaGraphProjection y)) ∧
      X '' K ⊆ V := by
  dsimp only
  intro hSide
  let e := extChartAt STModel p
  let z := e p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F
  have hF : F 0 = z := by
    change z+L 0 = z
    simp
  have hZ : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hX₀ : X 0 = p := by
    change e.symm (F 0) = p
    rw [hF]
    exact e.left_inv (mem_extChartAt_source p)
  have hC : ContinuousAt e.symm (F 0) := by
    rw [hF]
    exact (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hZ)
  have hX : ∀ᶠ y in 𝓝 (0 : SpaceTimeModel), X y ∈ V :=
    (show ContinuousAt X 0 from hC.comp F.continuous.continuousAt).tendsto.eventually (by rw [hX₀]; exact hV.mem_nhds hpV)
  have hP := H.actual_horizon_past_graph_near_center hpI L b hSide
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hP.and hX)
  refine ⟨R,hR,fun y hy => (h hy).1.1,fun y hy => (h hy).1.2,
    ?_⟩
  rintro m ⟨y,hy,hyEq⟩
  change X y = m at hyEq
  rw [← hyEq]
  exact (h hy).2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_past_graph_ball