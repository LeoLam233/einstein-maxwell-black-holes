import CAUSAL_ACTUAL_FROZEN_CONE_INCREMENTS
import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING

open Set Filter Function MeasureTheory
open scoped Topology RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem actualS1_ae_nonnegative_projected_speed_bounds_same_chord
    (T : E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ)
    {L : NNReal} (lip : LipschitzOnWith L γ (Ioo a b))
    (vel : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo a b →
      DifferentiableAt ℝ γ r ∧ 0 ≤ T (deriv γ r))
    (s t : ℝ) (S : s ∈ Ioo a b) (U : t ∈ Ioo a b) (st : s ≤ t) :
    0 ≤ T (γ t - γ s) := by
  let f := T ∘ γ
  have lc : LipschitzOnWith (‖T‖₊ * L) f (Ioo a b) :=
    T.lipschitzWith.comp_lipschitzOnWith lip
  have D : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo a b → 0 ≤ deriv f r := by
    filter_upwards [vel] with r R U
    obtain ⟨d, dT⟩ := R U
    rw [(T.hasFDerivAt.comp_hasDerivAt r d.hasDerivAt).deriv]
    exact dT
  rw [map_sub]
  simpa only [zero_mul, f, comp_apply] using
    actualS1_strict_ae_conormal_price_integrates_on_the_same_curve a b 0 f lc D s t S U st

/-- The frozen local cone bounds the same physical displacement even
for the Lipschitz original limit arc. Neither endpoint, in particular
the original corner at the turn, is required to have a derivative. -/
theorem actualS1_frozen_cone_ae_native_velocities_bound_same_physical_displacement
    (T : E →L[ℝ] ℝ) (X : E →L[ℝ] F) (γ : ℝ → E) (a b C : ℝ) (C0 : 0 ≤ C)
    {L : NNReal} (lip : LipschitzOnWith L γ (Ioo a b))
    (vel : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo a b →
      DifferentiableAt ℝ γ r ∧ deriv γ r ∈ actualFrozenCausalCone T X C)
    (s t : ℝ) (S : s ∈ Ioo a b) (U : t ∈ Ioo a b) (st : s ≤ t) :
    γ t - γ s ∈ actualFrozenCausalCone T X C := by
  have hz : 0 ≤ T (γ t - γ s) := by
    refine actualS1_ae_nonnegative_projected_speed_bounds_same_chord T γ a b lip ?_ s t S U st
    filter_upwards [vel] with r R V
    exact ⟨(R V).1, (R V).2.1⟩
  let u := X (γ t - γ s)
  refine ⟨hz, ?_⟩
  change ‖u‖ ≤ C * T (γ t - γ s)
  by_cases u0 : u = 0
  · rw [u0, norm_zero]
    exact mul_nonneg C0 hz
  have up : 0 < ‖u‖ := norm_pos_iff.mpr u0
  let A := (‖u‖ * C) • T - (innerSL ℝ u).comp X
  have HA : 0 ≤ A (γ t - γ s) := by
    refine actualS1_ae_nonnegative_projected_speed_bounds_same_chord A γ a b lip ?_ s t S U st
    filter_upwards [vel] with r R V
    obtain ⟨d, dC⟩ := R V
    refine ⟨d, ?_⟩
    change 0 ≤ (‖u‖ * C) * T (deriv γ r) - inner ℝ u (X (deriv γ r))
    have dB : ‖X (deriv γ r)‖ ≤ C * T (deriv γ r) := dC.2
    have i := (le_abs_self (inner ℝ u (X (deriv γ r)))).trans
      (abs_real_inner_le_norm u (X (deriv γ r)))
    have B := mul_le_mul_of_nonneg_left dB (norm_nonneg u)
    nlinarith only [i, B]
  change 0 ≤ (‖u‖ * C) * T (γ t - γ s) - inner ℝ u u at HA
  rw [real_inner_self_eq_norm_sq] at HA
  apply le_of_mul_le_mul_left _ up
  nlinarith only [HA]

/-- One obtains the sharp first spatial jet of a genuine rough
causal chord at its null face if the cone collapses to the center
Minkowski cone and the face has its genuine first jet. This is
a quantitative norm saturation argument; no smoothness of the
parameterized arc at the turn or generator ODE is assumed. -/
theorem actualS1_same_null_face_chord_jet_from_cone_and_graph
    (u : F) (hu : ‖u‖ = 1) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ (t : ℝ) (y : F), 0 < t →
      ‖y‖ ≤ (1 + δ) * t →
      |t - inner ℝ u y| ≤ δ * ‖y‖ →
      ‖y - t • u‖ ≤ η * t := by
  let δ := min 1 (η^2 / 8)
  have δ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δη : δ ≤ η^2 / 8 := min_le_right _ _
  refine ⟨δ, δ0, ?_⟩
  intro t y t0 cone hg
  let w := t⁻¹ • y
  have Y : t • w = y := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ t0.ne', one_smul]
  have NY : ‖y‖ = t * ‖w‖ := by
    rw [← Y, norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  have W : ‖w‖ ≤ 1 + δ := by
    rw [NY] at cone
    exact le_of_mul_le_mul_left (cone.trans_eq (mul_comm _ _)) t0
  have H : |t - inner ℝ u y| = t * |1 - inner ℝ u w| := by
    rw [← Y, real_inner_smul_right,
      show t - t * inner ℝ u w = t * (1 - inner ℝ u w) by ring,
      abs_mul, abs_of_pos t0]
  rw [H, NY] at hg
  have h : |1-inner ℝ u w|≤δ*‖w‖ := le_of_mul_le_mul_left (hg.trans_eq (mul_left_comm _ _ _)) t0
  have hi := (abs_le.mp h).2.trans (mul_le_mul_of_nonneg_left W δ0.le)
  have W2 := mul_le_mul W W (norm_nonneg w) (show 0 ≤ 1 + δ by positivity)
  have D2 := mul_le_mul_of_nonneg_left δ1 δ0.le
  have I := real_inner_self_eq_norm_sq (w - u)
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu] at I
  have sym : inner ℝ w u=inner ℝ u w := real_inner_comm _ _
  rw [sym] at I
  have N : ‖w - u‖ ^ 2 ≤ η ^ 2 := by
    nlinarith only [I, hi, W2, D2, δη, δ0.le]
  have P : ‖w - u‖ ≤ η := by
    by_contra! bad
    have P := mul_pos (sub_pos.mpr bad) (show 0 < ‖w - u‖ + η by positivity)
    nlinarith only [N, P]
  rw [← Y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  exact (mul_le_mul_of_nonneg_left P t0.le).trans_eq (mul_comm _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_frozen_cone_ae_native_velocities_bound_same_physical_displacement
#print axioms EMClassification.Tod4.actualS1_same_null_face_chord_jet_from_cone_and_graph
