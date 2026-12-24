import TOD2_NORM_KILLING_SKEW_CANCELLATION_BUDGET

/-! Price the same real scalar in the same literal chart
notation as the proved full Killing derivative. Do not make
the elaborator unify a second packing of the field basis. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3950
set_option maxHeartbeats 900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_killing_skew_literal_scalar_price
    (G : Cov2) (j N : E→F) (T : F→F)
    (x : E) (i : Ix3) (a b : Ix4) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (kill : normKillingNear G T (j x))
    (A₀ U₀ R₀ S₀ : ℝ) :
    let A := fun y=>normCutWrittenFrame j N y a
    let B := fun y=>normCutWrittenFrame j N y b
    let u := endUnitAxis i
    let U := fderiv ℝ j x u
    let g := chartB G (j x)
    let D (V : E→F) := normCutPullNabla G j V x u
    let R Z W Q := g (normChartCurvature G (j x) Z W (T (j x))) Q
    |R U (A x) (B x)|≤4*U₀*R₀ →
    |R (A x) (B x) U|≤4*U₀*R₀ →
    |R (B x) U (A x)|≤4*U₀*R₀ →
    |g (normChartNabla G T (j x) (D A)) (B x)|≤4*A₀*S₀ →
    |g (normChartNabla G T (j x) (A x)) (D B)|≤4*A₀*S₀ →
    |fderiv ℝ (fun y=>normCutKillingSkew G j N T y a b) x u|≤6*U₀*R₀+8*A₀*S₀ := by
  dsimp only
  intro p₀ p₁ p₂ b₁ b₂
  have derivative := (norm_cut_actual_Killing_component_first_derivatives G j N T x i a b M hj hN hT kill).2
  dsimp only at derivative
  exact norm_killing_skew_derivative_scalar_budget _ _ _ _ _ _ A₀ U₀ R₀ S₀ derivative p₀ p₁ p₂ b₁ b₂

end
end EMClassification
#print axioms EMClassification.norm_cut_killing_skew_literal_scalar_price

