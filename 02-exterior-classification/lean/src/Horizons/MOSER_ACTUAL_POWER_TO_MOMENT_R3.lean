import TOD6_HORIZON_MOSER_ACTUAL_NESTED_BALL_STEP_R2
import TOD6_HORIZON_MOSER_POWER_ENERGY_PRICE_R4
import TOD6_HORIZON_MOSER_POWER_TERM_RESTRICT

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Assemble the actual energy estimates into the paper's single
uniform p⁴/(t−s)² step, with exactly the same moments. -/
theorem horizon_moser_actual_power_to_moment :
    ∃ S : NNReal, ∀ {c M J C K : ℝ}, 0 < c → 0 ≤ J → 0 ≤ C → 0 ≤ K →
    ∀ (η W Z : SpaceModel → ℝ) (n : ℕ) (_hn : 0 < n) {s t : ℝ},
      s < t → t-s ≤ 1 →
      let p := (2:ℝ)*(n:ℝ)
      let U := fun x => η x*W x^n
      let L := closedBall (0:SpaceModel) t
      let μ := (volume : Measure SpaceModel).restrict L
      let D := fun x => ‖fderiv ℝ η x‖
      let A₁ := (C+J)/c+J^2/c^2
      let A₂ := 2+4*M^2/c^2+J/c
      let A := A₁+A₂*(2*K)^2
      (∃ CU : NNReal, LipschitzWith CU U) → HasCompactSupport U →
      tsupport U ⊆ L → (∀ x, t < ‖x‖ → U x=0) →
      (∀ x ∈ closedBall (0:SpaceModel) s, η x=1) →
      (∀ x ∈ L, 0 ≤ η x ∧ η x ≤ 1 ∧ D x ≤ 2*K/(t-s) ∧ 1 ≤ W x) →
      (∀ᵐ x ∂μ, DifferentiableAt ℝ η x ∧ DifferentiableAt ℝ W x ∧
        0 ≤ η x ∧ 1 ≤ W x ∧ ‖fderiv ℝ W x‖ ≤ Z x) →
      Integrable (fun x => ‖fderiv ℝ U x‖^2) μ →
      Integrable (fun x => W x^(2*n)) μ →
      Integrable (fun x => W x^(2*n)*η x^2) μ →
      Integrable (fun x => W x^(2*n)*D x^2) μ →
      Integrable (fun x => W x^(2*n)*η x^2*Z x^2) μ →
      ((c/2)*(∫ x, W x^(2*n)*η x^2*Z x^2 ∂μ) ≤
        (C+J+(p*J)^2/c)*(∫ x, W x^(2*n)*η x^2 ∂μ) +
        (4*M^2/c+J)*(∫ x, W x^(2*n)*D x^2 ∂μ)) →
      (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
        (((S:ℝ)^2)*A*p^4/(t-s)^2)^p⁻¹*(∫ x, W x^(2*n) ∂μ)^p⁻¹ := by
  obtain ⟨S,hSob⟩ := horizon_moser_actual_nested_ball_step
  refine ⟨S,?_⟩
  intro c M J C K hc hJ hC hK η W Z n hn s t hst hg p U L μ D A₁ A₂ A
    hLip hUK hUS hOff hOne hLocal hDiff hI hIw hIη hID hIZ hE
  obtain ⟨CU,hCU⟩ := hLip
  have hL : MeasurableSet L := isClosed_closedBall.measurableSet
  have hp : 1 ≤ p := by dsimp [p]; norm_cast; omega
  have hA₀ : 0 ≤ A := by dsimp [A,A₁,A₂]; positivity
  let E := A*p^4/(t-s)^2
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hCm : 0 ≤ C+J+(p*J)^2/c := by positivity
  have hDm : 0 ≤ 4*M^2/c+J := by positivity
  have hN : (4*(n:ℝ)^2/c) = p^2/c := by dsimp [p]; ring
  have hI₀ := horizon_moser_same_power_sobolev_energy μ η W Z n hc hDiff hI hID hIZ hE
  rw [hN] at hI₀
  have hTerms := horizon_integral_moser_power_term_bounds volume W η (2*n)
    (D:=2*K/(t-s)) (by positivity)
    (fun x hx => zero_le_one.trans (hLocal x hx).2.2.2)
    (fun x hx => ⟨(hLocal x hx).1,(hLocal x hx).2.1⟩)
    (fun x hx => (hLocal x hx).2.2.1)
    hL hIw hIη hID
  let V := ∫ x, W x^(2*n) ∂μ
  have hV : 0 ≤ V := integral_nonneg (fun x => by change 0 ≤ W x^(2*n); rw [pow_mul]; positivity)
  have hEprice := horizon_moser_power_energy_price (M:=M) (K:=K) hc hJ hC p (t-s) hp (sub_pos.mpr hst) hg
  have hCut : (∫ x, ‖fderiv ℝ U x‖^2) ≤ E*V := by
    rw [horizon_integral_true_fderiv_square_restrict volume U hL hUS]
    calc
      _ ≤ _ := hI₀
      _ ≤ ((p^2/c)*(C+J+(p*J)^2/c))*V+
        (2+(p^2/c)*(4*M^2/c+J))*((2*K/(t-s))^2*V) := add_le_add
          (mul_le_mul_of_nonneg_left hTerms.1 (by positivity))
          (mul_le_mul_of_nonneg_left hTerms.2 (by positivity))
      _ = ((p^2/c)*(C+J+(p*J)^2/c)+(2+(p^2/c)*(4*M^2/c+J))*(2*K/(t-s))^2)*V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hEprice hV
  have hh := hSob W η n hn CU s t E hE₀ hCU hUK hOff hOne hCut
  have hCert : (S:ℝ)^2*E = (S:ℝ)^2*A*p^4/(t-s)^2 := by dsimp [E]; ring
  simpa only [hCert] using hh

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_power_to_moment