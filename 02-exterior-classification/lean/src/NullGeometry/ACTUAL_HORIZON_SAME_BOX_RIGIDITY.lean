import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_ACTUAL_HORIZON_SAME_BOX_NULL
import TOD6_ACTUAL_HORIZON_SMOOTH_GRAPH_RIGIDITY_R3
open Set Filter Function MeasureTheory Metric Matrix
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

theorem same_box_smooth_local_rigidity {p : M} {V : Set M} (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0)
    {O : Set SpaceModel} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hb : ContDiffOn ℝ ∞ D.b O) :
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let z := extChartAt STModel p p
      let X := fun u : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
      let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
      let k := chartGradient G (horizonActualGraphDefining D.b)
      (∀ a b : SpaceModel, ∃ c : SpaceModel, fderiv ℝ X x c = immersionSecond G X x a b) ∧
      (fun i => k (X x) i) ⬝ᵥ (Matrix.of (ricci G (X x)) *ᵥ fun j => k (X x) j) = 0 ∧
      (∀ u v, chartB G (X x) (k (X x)) u = 0 → chartB G (X x) (k (X x)) v = 0 →
        chartB G (X x) (chartCovariantVectorSlot G k (X x) u) v = 0) ∧
      (∀ a : SpaceModel, chartB (coordTensor H.F p) (z+D.L (X x))
        (D.L (k (X x))) (D.L (fderiv ℝ X x a)) = 0) := by
  obtain ⟨rw,hrw,hW⟩ := D.homogeneous_weak hZero
  obtain ⟨rn,hrn,hN⟩ := D.null_of_smooth_on hZero hO hO₀ hb
  let X := fun u : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
  have hX : Continuous X :=
    (fluxBoxFrame 1 (by norm_num)).continuous.comp (D.lip.continuous.prodMk continuous_id)
  have hX₀ : X 0 = 0 := by
    change fluxBoxFrame 1 (by norm_num) (D.b 0,0) = 0
    rw [D.center]
    exact (fluxBoxFrame 1 (by norm_num)).map_zero
  have hLocal : O ∩ X ⁻¹' ball 0 D.R ∈ 𝓝 (0 : SpaceModel) := by
    apply inter_mem (hO.mem_nhds hO₀)
    exact (isOpen_ball.preimage hX).mem_nhds (by
      change X 0 ∈ ball 0 D.R
      rw [hX₀]
      exact mem_ball_self D.radius_pos)
  obtain ⟨r₀,hr₀,hR₀⟩ := Metric.nhds_basis_ball.mem_iff.mp hLocal
  let r := min r₀ (min rw rn)
  have hr : 0 < r := lt_min hr₀ (lt_min hrw hrn)
  have hSubO : ball (0:SpaceModel) r ⊆ O :=
    fun _ hx => (hR₀ (ball_subset_ball (min_le_left _ _) hx)).1
  have hSubW : ball (0:SpaceModel) r ⊆ ball 0 rw :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hSubN : ball (0:SpaceModel) r ⊆ ball 0 rn :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,hr,?_⟩
  apply H.actual_horizon_smooth_graph_totally_geodesic_and_Maxwell p (extChartAt STModel p p) D.L
    D.b isOpen_ball (hb.mono hSubO)
  · intro x hx
    apply D.written_box (X x)
    exact ball_subset_closedBall ((hR₀ (ball_subset_ball (min_le_left _ _) hx)).2)
  · exact fun x hx => hN x (hSubN hx)
  · exact fun ψ hψ hS => hW ψ hψ (hS.trans hSubW)

end ActualHorizonGraphBox
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.same_box_smooth_local_rigidity
