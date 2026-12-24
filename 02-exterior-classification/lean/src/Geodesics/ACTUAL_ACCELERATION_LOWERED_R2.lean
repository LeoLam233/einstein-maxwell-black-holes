import GEODESIC_NORMAL_ALGEBRA_JETS_R6
import GEODESIC_FIELD_R3

open scoped BigOperators
namespace EMClassification

variable {I : Type*} [Fintype I]

/-- Polarizing only the two contracted velocity slots, without
commuting a metric derivative with a metric index. -/
theorem writtenChristoffel_quadratic (D : I → I → I → ℝ) (v : I → ℝ) (r : I) :
    (∑ i, ∑ j, (actualChristoffelNumerator D r i j / 2) * v i * v j) =
      (∑ i, ∑ j, D i r j * v i * v j) -
        (∑ i, ∑ j, D r i j * v i * v j) / 2 := by
  let F (i j : I) := D i r j * v i * v j
  let H (i j : I) := D r i j * v i * v j
  have hswap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  have h (i j : I) : (actualChristoffelNumerator D r i j / 2) * v i * v j =
      (F i j + F j i - H i j) / 2 := by
    unfold actualChristoffelNumerator F H
    ring
  simp_rw [h]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hswap]
  change (((∑ i, ∑ j, F i j) + (∑ i, ∑ j, F i j)) - (∑ i, ∑ j, H i j)) / 2 =
    (∑ i, ∑ j, F i j) - (∑ i, ∑ j, H i j) / 2
  ring

/-- Lower the true coordinate acceleration once. This row form makes
the cancellation in the energy and Gauss derivatives explicit. -/
theorem writtenAcceleration_row (g : I → I → ℝ) (Γ D : I → I → I → ℝ)
    (hΓ : ∀ r i j, ∑ a, g r a * Γ a i j = actualChristoffelNumerator D r i j / 2)
    (v : I → ℝ) (r : I) :
    (∑ a, g r a * (-(∑ i, ∑ j, Γ a i j * v i * v j))) =
      (∑ i, ∑ j, D r i j * v i * v j) / 2 -
      (∑ i, ∑ j, D i r j * v i * v j) := by
  calc
    _ = -(∑ i, ∑ j, (∑ a, g r a * Γ a i j) * v i * v j) := by
      simp only [mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [hΓ]; rw [writtenChristoffel_quadratic,neg_sub]

theorem geodesicField_lowered (G : Cov2) (x v : SpaceTimeModel) (hdet : (G x).det ≠ 0)
    (r : Ix4) :
    let D := fun k i j => chartPartial (fun y => G y i j) x k
    (∑ a, G x r a * (geodesicField G (x,v)).2 a) =
      (∑ i, ∑ j, D r i j * v i * v j) / 2 -
      (∑ i, ∑ j, D i r j * v i * v j) := by
  let D := fun k i j => chartPartial (fun y => G y i j) x k
  have hinv (i j : Ix4) : (∑ a, G x i a * (G x)⁻¹ a j) = if i = j then 1 else 0 := by
    change (G x * (G x)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
  have hΓ (b i j : Ix4) :
      ∑ a, G x b a * christoffel G x a i j = actualChristoffelNumerator D b i j / 2 :=
    actualChristoffel_lower (G x) (fun a b => (G x)⁻¹ a b) D hinv b i j
  exact writtenAcceleration_row (G x) (christoffel G x) D hΓ (fun i => v i) r

end EMClassification
#print axioms EMClassification.writtenChristoffel_quadratic
#print axioms EMClassification.writtenAcceleration_row
#print axioms EMClassification.geodesicField_lowered
