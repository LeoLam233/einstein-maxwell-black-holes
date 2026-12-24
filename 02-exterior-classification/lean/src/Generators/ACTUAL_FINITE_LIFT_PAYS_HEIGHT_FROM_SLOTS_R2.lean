import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_WRITTEN_JET
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_NORMALIZED_QUADRATIC_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def horizonTubeS : ℝ × (B × ℝ) := (1,0,0)
def horizonTubeR : ℝ × (B × ℝ) := (0,0,1)
def horizonTubeB (b : B) : ℝ × (B × ℝ) := (0,b,0)

theorem horizon_tube_velocity_decomposes_slots
    (J : (ℝ × (B × ℝ)) →L[ℝ] SpaceTimeModel) (v : ℝ × (B × ℝ)) :
    J v = v.1 • J (horizonTubeS (B:=B)) + J (horizonTubeB v.2.1) +
      v.2.2 • J (horizonTubeR (B:=B)) := by
  have h : v.1 • (horizonTubeS (B:=B)) + horizonTubeB v.2.1 +
      v.2.2 • (horizonTubeR (B:=B)) = v := by
    rcases v with ⟨s,b,r⟩
    ext <;> simp [horizonTubeS,horizonTubeB,horizonTubeR]
  exact ((congrArg J h).symm.trans (by simp only [map_add,map_smul]))

/-- The physical quadratic bound and original inverse derivative
supply the finite-tube height jet to the actual path-lift proof.
The three parameter slots come from the same derivative v. -/
theorem horizon_original_tube_velocity_pays_finite_height
    {G : Cov2} {O : Set SpaceTimeModel} {T : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O T) {x : SpaceTimeModel} (hx : x ∈ O)
    (J : (ℝ × (B × ℝ)) →L[ℝ] SpaceTimeModel) (v : ℝ × (B × ℝ))
    (a P κ u E C₀ d amin amax : ℝ) :
    let N := J (horizonTubeR (B:=B))
    let U := J (horizonTubeS (B:=B))
    let W := fun b : B => J (horizonTubeB b)
    let ζ := (P*v.1)⁻¹
    let du := (v.2.2*ζ-κ*u)/P
    0 < P → 0 < amin → amin ≤ a → a ≤ amax → 0 ≤ C₀ → 0 < d →
    (∀ V W, chartB G x V W = chartB G x W V) →
    chartB G x N N = 0 → chartB G x N U = a →
    (∀ b, chartB G x N (W b) = 0) →
    0 < chartB G x N (T x) →
    chartB G x U U = -2*a*κ*(P*u)+E →
    |E| ≤ C₀*(P*u)^2 →
    (∀ b, |chartB G x U (W b)| ≤ C₀*(P*u*‖b‖)) →
    (∀ b, d*‖b‖^2 ≤ chartB G x (W b) (W b)) →
    ChartTimelike G T x (J v) →
    0 < v.1 ∧ du ≤ ((C₀+C₀^2/(d/2))/(2*amin))*u^2 - (d/(4*amax))*‖ζ • v.2.1‖^2 := by
  dsimp only
  intro hP hMin ha₀ ha₁ hC hd hSym hN hNU hNB hPast hss hE hB hQ hTime
  let U := J (horizonTubeS (B:=B))
  let N := J (horizonTubeR (B:=B))
  let W := fun b : B => J (horizonTubeB b)
  have hW (s : ℝ) (b : B) : W (s • b) = s • W b := by
    unfold W horizonTubeB
    rw [← map_smul]
    congr 1
    simp
  rw [horizon_tube_velocity_decomposes_slots J v] at hTime
  obtain ⟨hs,hT⟩ := horizon_actual_finite_lift_normalized_quadratic C hx N U (W v.2.1)
    v.1 v.2.2 a P κ u E hP (lt_of_lt_of_le hMin ha₀) hSym hN hNU
      (hNB _) hPast hss hTime
  let ζ := (P*v.1)⁻¹
  let b := ζ • v.2.1
  have hB' := hB b
  have hQ' := hQ b
  change |chartB G x U (W b)| ≤ C₀*(P*u*‖b‖) at hB'
  change d*‖b‖^2 ≤ chartB G x (W b) (W b) at hQ'
  dsimp only [b] at hB' hQ'
  rw [hW ζ v.2.1] at hB' hQ'
  refine ⟨hs,horizon_original_finite_lift_inequality_from_chart_values P a κ u _
    E (chartB G x U (ζ • W v.2.1)) (chartB G x (ζ • W v.2.1) (ζ • W v.2.1))
    C₀ d amin amax ‖b‖ hP hMin ha₀ ha₁ hC hd hE hB' hQ' hT⟩

end
end EMClassification
#print axioms EMClassification.horizon_original_tube_velocity_pays_finite_height
