import DOC_ACTUAL_AF_ZEROTH_RADIUS_R2

open Set
open scoped BigOperators Manifold
namespace EMClassification

theorem real_three_coefficient_floor (c a b : ℝ) (hc : |c| ≤ 1/6) :
    -(1/12 : ℝ) * (a^2+b^2) ≤ c*a*b := by
  have absBound : |c * a * b| ≤ (1/6 : ℝ) * (|a| * |b|) := by
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg a) (abs_nonneg b))
  have ab : 2 * |a| * |b| ≤ a^2+b^2 := by
    nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  linarith only [neg_abs_le (c*a*b),absBound,ab]

theorem actualAF_quadratic_floor {R α : ℝ} {h K : SpatialCov2} (af : AFFalloff R α h K) :
    ∃ D ≥ R, ∀ X : SpaceModel, D < ‖X‖ → ∀ v : SpaceModel,
      (1/2 : ℝ) * ‖v‖^2 ≤ ∑ i : Ix3, ∑ j : Ix3, h X i j * v i * v j := by
  obtain ⟨D,hd,af₀⟩ := af.common_zeroth_radius (δ:=1/6) (by norm_num)
  refine ⟨D,hd,?_⟩
  intro X hX v
  let c : Ix3 → Ix3 → ℝ := fun i j => if i=j then 1 else 0
  have base : (∑ i : Ix3, ∑ j : Ix3, c i j * v i * v j) = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [c,pow_two]
    · intro j _ ne
      simp [c,Ne.symm ne]
    · intro none
      exact False.elim (none (Finset.mem_univ i))
  have lower : (∑ i : Ix3, ∑ j : Ix3, -(1/12 : ℝ) * ((v i)^2+(v j)^2)) =
      -(1/2 : ℝ) * ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    ring
  have sumle : (∑ i : Ix3, ∑ j : Ix3, -(1/12 : ℝ) * ((v i)^2+(v j)^2)) ≤
      ∑ i : Ix3, ∑ j : Ix3, (h X i j-c i j) * v i * v j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact real_three_coefficient_floor (h X i j-c i j) (v i) (v j) (af₀ X hX i j).1
  rw [lower] at sumle
  simp only [sub_mul,Finset.sum_sub_distrib,base] at sumle
  linarith only [sumle]

end EMClassification

#print axioms EMClassification.real_three_coefficient_floor
#print axioms EMClassification.actualAF_quadratic_floor
