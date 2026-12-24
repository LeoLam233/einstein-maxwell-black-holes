import TOD6_HORIZON_LOG_CACCIOPPOLI_R4

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The divided original drift stays uniformly bounded as τ tends to
zero; no derivative of a coefficient appears. -/
theorem horizon_log_drift_bound {v τ b B : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ)
    (hb : |b| ≤ B) : |-b*v/(v+τ)| ≤ B := by
  have hP : 0 < v+τ := add_pos_of_nonneg_of_pos hv hτ
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hv,abs_of_pos hP]
  apply (div_le_iff₀ hP).2
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  exact (mul_le_mul_of_nonneg_right hb hv).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hτ.le) hB)

theorem horizon_log_young_lower {c₀ J d : ℝ} (hc₀ : 0 < c₀) :
    -(c₀/2*d^2 + J^2/(2*c₀)) ≤ J*d := by
  have hQ := sq_nonneg (c₀*d+J)
  have hDen : 0 < 2*c₀ := by positivity
  apply (le_of_mul_le_mul_left ?_ hDen)
  have hE : (2*c₀) * (-(c₀/2*d^2 + J^2/(2*c₀))) = -(c₀^2*d^2+J^2) := by
    field_simp
  rw [hE]
  nlinarith only [hQ]

/-- Coercive part of the logarithmic equation in the true finite
written chart. The estimate is uniform in the regularization τ. -/
theorem horizon_log_flux_coercive
    {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (D J : ι → ℝ)
    {c₀ B : ℝ} (hc₀ : 0 < c₀) (_hB : 0 ≤ B)
    (hJ : ∀ i, |J i| ≤ B)
    (hA : c₀*(∑ i, D i^2) ≤ ∑ i, (∑ j, A i j*D j)*D i) :
    (c₀/2)*(∑ i, D i^2)- (Fintype.card ι : ℝ)*B^2/(2*c₀) ≤
      ∑ i, ((∑ j, A i j*D j)+J i)*D i := by
  have hEach (i : ι) : -(c₀/2*D i^2+B^2/(2*c₀)) ≤ J i*D i := by
    have hSq : J i^2 ≤ B^2 := by
      nlinarith only [hJ i,abs_nonneg (J i),sq_abs (J i)]
    have hq : J i^2/(2*c₀) ≤ B^2/(2*c₀) :=
      div_le_div_of_nonneg_right hSq (by positivity)
    calc
      _ ≤ -(c₀/2*D i^2 + J i^2/(2*c₀)) := neg_le_neg (add_le_add (le_refl _) hq)
      _ ≤ _ := horizon_log_young_lower hc₀
  have hY := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hEach i)
  simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hY
  simp only [add_mul,Finset.sum_add_distrib]
  simp only [div_eq_mul_inv] at hY ⊢
  nlinarith only [hA,hY]

end
end EMClassification
#print axioms EMClassification.horizon_log_drift_bound
#print axioms EMClassification.horizon_log_young_lower
#print axioms EMClassification.horizon_log_flux_coercive