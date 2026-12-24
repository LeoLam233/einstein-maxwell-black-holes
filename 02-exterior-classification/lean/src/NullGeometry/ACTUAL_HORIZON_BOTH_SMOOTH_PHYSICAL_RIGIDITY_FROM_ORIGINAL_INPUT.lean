import TOD6_ACTUAL_HORIZON_BOTH_ZERO_BOXES_FROM_ORIGINAL_INPUT_R3
import TOD6_ACTUAL_HORIZON_SAME_BOX_FULL_RIGIDITY_LOCAL_HODGE
import TOD4_HORIZON_ACTUAL_SAME_BOX_SMOOTH_R9

open Set Filter Function MeasureTheory Metric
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

/-- The original horizon's complete local conclusion on the very
    same box: smooth lower graph, nullity, total geodesicity, and
    physical F and the local physical Hodge dual on all tangents. -/
def OriginalSmoothPhysicalHorizon (D : H.ActualHorizonGraphBox p V) : Prop :=
    ∃ r > 0, ContDiffOn ℝ ∞ D.b (ball (0:SpaceModel) r) ∧
      ∀ x ∈ ball (0:SpaceModel) r,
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
        (D.L (k (X x))) (D.L (fderiv ℝ X x a)) = 0)

theorem original_horizon_physical_rigidity_of_its_own_zero_box
    (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) :
    D.OriginalSmoothPhysicalHorizon := by
  obtain ⟨r,hr,hb⟩ := D.actual_box_original_horizon_smooth hZero
  obtain ⟨s,hs,hRigid⟩ := D.same_box_smooth_horizon_null_rigidity_with_local_Hodge hZero
    isOpen_ball (mem_ball_self hr) hb
  exact ⟨min r s,lt_min hr hs,hb.mono (ball_subset_ball (min_le_left _ _)),
    fun x hx => hRigid x (ball_subset_ball (min_le_right _ _) hx)⟩

end ClassificationInput.ActualHorizonGraphBox

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem original_future_horizon_smooth_physical_rigidity
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∃ D : H.ActualHorizonGraphBox p V, D.OriginalSmoothPhysicalHorizon := by
  obtain ⟨V,hV,hpV,⟨D⟩,hZero⟩ := H.original_future_horizon_box_and_zero hp hpI
  exact ⟨V,hV,hpV,D,D.original_horizon_physical_rigidity_of_its_own_zero_box hZero⟩

theorem original_past_horizon_smooth_physical_rigidity
    {p : M} (hp : p ∈ H.HminusClosed)
    (hpI : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd) :
    let H' := H.horizonTimeReverse
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∃ D : H'.ActualHorizonGraphBox p V, D.OriginalSmoothPhysicalHorizon := by
  dsimp only
  let H' := H.horizonTimeReverse
  have hp' : p ∈ H'.HplusClosed := by rw [H.horizonTimeReverse_future_horizon]; exact hp
  have hpI' : p ∈ chronoFuture H'.g H'.timeDirection H'.saturatedEnd := by
    rw [H.horizonTimeReverse_chronoFuture]
    exact hpI
  exact H'.original_future_horizon_smooth_physical_rigidity hp' hpI'

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.original_horizon_physical_rigidity_of_its_own_zero_box
#print axioms EMClassification.ClassificationInput.original_future_horizon_smooth_physical_rigidity
#print axioms EMClassification.ClassificationInput.original_past_horizon_smooth_physical_rigidity