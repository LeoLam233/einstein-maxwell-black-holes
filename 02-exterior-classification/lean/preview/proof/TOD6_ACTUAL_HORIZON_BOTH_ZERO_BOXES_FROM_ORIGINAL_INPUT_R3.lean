import TOD2_NORM_ACTUAL_NEGATIVE_LIMIT_AND_HORIZON_RAY_REGION_R2
import TOD6_ACTUAL_PAST_HORIZON_SAME_BOX_AREA_ZERO
import DOC_ACTUAL_OPEN_TAIL_TUBE_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

variable [MeasurableSpace M] [BorelSpace M]

/-- Original visible H⁺ admits its graph box and its own zero-area
    distribution from the original H alone. -/
theorem original_future_horizon_box_and_zero
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ Nonempty (H.ActualHorizonGraphBox p V) ∧
      (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → H.actualNullAreaDistribution
          (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) := by
  obtain ⟨R,hR,hU⟩ := H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end.exists
  let e : SpaceModel := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp only [e,PiLp.norm_single,Real.norm_eq_abs,abs_one]
  let xFar : SpaceModel := (|H.R|+1) • e
  have hFar : H.R < ‖xFar‖ := by
    have hpos : 0 < |H.R|+1 := by positivity
    have hle := le_abs_self H.R
    dsimp only [xFar]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,he,mul_one]
    linarith
  let x₀ : H.outside := (H.actualTailCut ⟨xFar,hFar⟩).val
  let a₀ : ActualEndUnitSphere := ⟨e,by
    rwa [ActualEndUnitSphere,Metric.mem_sphere,dist_zero_right]⟩
  refine ⟨H.rayRegion R,hU,H.actual_open_future_horizon_in_rayRegion R hp hpI,
    H.actual_open_future_horizon_graph_box hU hp hpI,?_⟩
  intro φ hφ hK hS
  exact H.actualNullAreaDistribution_zero_on_open_ray_region (x₀:=x₀) xFar hFar
    (hR:=hR.far) hR a₀ hU hφ hK hS

/-- The very same statement for the original visible H⁻ with the
    explicit signed time reverse, not with an independently selected cut. -/
theorem original_past_horizon_signed_box_and_zero
    {p : M} (hp : p ∈ H.HminusClosed)
    (hpI : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd) :
    let H' := H.horizonTimeReverse
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ Nonempty (H'.ActualHorizonGraphBox p V) ∧
      (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → H'.actualNullAreaDistribution
          (chronoFuture H.g H.timeDirection H.saturatedEnd) φ = 0) := by
  dsimp only
  let H' := H.horizonTimeReverse
  have hp' : p ∈ H'.HplusClosed := by rw [H.horizonTimeReverse_future_horizon]; exact hp
  have hpI' : p ∈ chronoFuture H'.g H'.timeDirection H'.saturatedEnd := by
    rw [H.horizonTimeReverse_chronoFuture]
    exact hpI
  have h := H'.original_future_horizon_box_and_zero hp' hpI'
  rwa [H.horizonTimeReverse_chronoPast] at h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_future_horizon_box_and_zero
#print axioms EMClassification.ClassificationInput.original_past_horizon_signed_box_and_zero