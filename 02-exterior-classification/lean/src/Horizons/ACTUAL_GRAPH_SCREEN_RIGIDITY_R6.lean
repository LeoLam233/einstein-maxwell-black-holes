import TOD6_HORIZON_ACTUAL_GRAPH_SCREEN_BASE_R3
import TOD6_HORIZON_SCREEN_RICCATI_IMMERSION_RECEIPT
import TOD6_HORIZON_SCREEN_TRACE_IMMERSION
import TOD6_HORIZON_ACTUAL_SCREEN_C1_GERM_R4
import TOD6_HORIZON_ACTUAL_SCREEN_TRACE_DERIVATIVE_ZERO_R4
import TOD6_HORIZON_ACTUAL_PREGEODESIC_TANGENT_DERIVATIVE_R2
import TOD6_HORIZON_ACTUAL_NULL_SCREEN_RICCATI_R5
import TOD6_HORIZON_NULL_SHAPE_ZERO_ALL_TANGENT
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_HORIZON_ACTUAL_GRAPH_NULL_PREGEODESIC_R3

open Set Filter Function Matrix
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 550000

theorem horizon_actual_graph_screen_rigidity
    (G : Cov2) (b : SpaceModel → ℝ) {x : SpaceModel} (hb : ContDiffAt ℝ (1+1) b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let y₀ := X x
    let r := horizonActualGraphDefining b
    let k := chartGradient G r
    let Q := fun y => chartB G y (k y) (k y)
    let A := chartCovariantVectorSlot G k
    let B := chartB G y₀
    let κ := fun y => fderiv ℝ Q y (eAxis 0)/2
    ∀ U₀ V₀ : SpaceTimeModel,
    LightScreen B (k y₀) U₀ V₀ → MetricConnectionAt G y₀ →
    (∀ᶠ y in 𝓝 y₀, MetricConnectionAt G y) →
    ContDiffAt ℝ (1+1) k y₀ → DifferentiableAt ℝ κ y₀ →
    (∀ᶠ y in 𝓝 y₀, IsUnit (G y).det) →
    (∀ᶠ y in 𝓝 x, Q (X y) = 0 ∧
      A (X y) (k (X y)) = κ (X y) • k (X y)) →
    (∀ᶠ y in 𝓝 x, ∀ U V : SpaceTimeModel,
      LightScreen (chartB G (X y)) (k (X y)) U V →
      chartB G (X y) U (A (X y) U) + chartB G (X y) V (A (X y) V) = 0) →
    let ℛ := (fun i => k y₀ i) ⬝ᵥ (Matrix.of (ricci G y₀) *ᵥ fun j => k y₀ j)
    0 ≤ ℛ →
    (∀ u v, B (k y₀) u = 0 → B (k y₀) v = 0 → B (A y₀ u) v = 0) ∧ ℛ = 0 := by
  dsimp only
  intro U₀ V₀ hFrame hM hNear hK hκ hUnits hNullAcc hExp hRic
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let y₀ := X x
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let Q := fun y => chartB G y (k y) (k y)
  let A := chartCovariantVectorSlot G k
  let B := chartB G y₀
  let κ := fun y => fderiv ℝ Q y (eAxis 0)/2
  have hBase : ActualHorizonScreenBase G b x := actual_horizon_screen_base G b hb hM hNear hK hUnits
  have hReceipt := horizon_screen_riccati_receipt_on_actual_immersion G X k κ x U₀ V₀
    hBase.smoothI hK hκ hM hNear hFrame hBase.vert hBase.tangent hNullAcc hExp hBase.selfAdjoint hRic
  change HorizonScreenShapeZero G k y₀
  exact hReceipt.shapeZero

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_screen_rigidity
