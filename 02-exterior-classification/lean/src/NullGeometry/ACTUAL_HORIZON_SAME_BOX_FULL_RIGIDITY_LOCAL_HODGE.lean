import TOD6_ACTUAL_HORIZON_SAME_BOX_RIGIDITY
import TOD6_ACTUAL_HORIZON_SMOOTH_GRAPH_LOCAL_HODGE

open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem same_box_smooth_horizon_null_rigidity_with_local_Hodge
    (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0)
    {O : Set SpaceModel} (hO : IsOpen O) (hO₀ : 0 ∈ O) (hb : ContDiffOn ℝ ∞ D.b O) :
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let z := extChartAt STModel p p
      let X := fun u : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
      let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
      let k := chartGradient G (horizonActualGraphDefining D.b)
      let o := horizon_local_chart_orientation p
      chartB G (X x) (k (X x)) (k (X x)) = 0 ∧
      (∀ a b : SpaceModel, ∃ c : SpaceModel, fderiv ℝ X x c = immersionSecond G X x a b) ∧
      (∀ a : SpaceModel, chartB (coordTensor H.F p) (z+D.L (X x))
        (D.L (k (X x))) (D.L (fderiv ℝ X x a)) = 0) ∧
      (∀ a : SpaceModel, chartB (coordTensor (actualOrientedDual o H.g H.F) p) (z+D.L (X x))
        (D.L (k (X x))) (D.L (fderiv ℝ X x a)) = 0) := by
  obtain ⟨rR,hrR,hR⟩ := D.same_box_smooth_local_rigidity hZero hO hO₀ hb
  obtain ⟨rN,hrN,hN⟩ := D.null_of_smooth_on hZero hO hO₀ hb
  let X := fun u : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
  have hX : Continuous X :=
    (fluxBoxFrame 1 (by norm_num)).continuous.comp (D.lip.continuous.prodMk continuous_id)
  have hX₀ : X 0 = 0 := by
    change fluxBoxFrame 1 (by norm_num) (D.b 0,0) = 0
    rw [D.center]
    exact (fluxBoxFrame 1 (by norm_num)).map_zero
  have hNear : O ∩ X ⁻¹' ball 0 D.R ∈ 𝓝 (0 : SpaceModel) := by
    apply inter_mem (hO.mem_nhds hO₀)
    exact (isOpen_ball.preimage hX).mem_nhds (by
      change X 0 ∈ ball 0 D.R
      rw [hX₀]
      exact mem_ball_self D.radius_pos)
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_ball.mem_iff.mp hNear
  let r := min δ (min rN rR)
  refine ⟨r,lt_min hδ (lt_min hrN hrR),?_⟩
  intro x hx
  have hx0 := hK (ball_subset_ball (min_le_left _ _) hx)
  have hxN := ball_subset_ball ((min_le_right δ _).trans (min_le_left rN rR)) hx
  have hxR := ball_subset_ball ((min_le_right δ _).trans (min_le_right rN rR)) hx
  obtain ⟨htg,hRic,_,hF⟩ := hR x hxR
  have hz := D.written_box (X x) (ball_subset_closedBall hx0.2)
  exact ⟨hN x hxN,htg,hF,H.actual_null_graph_local_Hodge_pullback_zero p (extChartAt STModel p p) D.L
    D.b x ((hb.contDiffAt (hO.mem_nhds hx0.1)).differentiableAt (by simp)) hz (hN x hxN) hRic⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.same_box_smooth_horizon_null_rigidity_with_local_Hodge
