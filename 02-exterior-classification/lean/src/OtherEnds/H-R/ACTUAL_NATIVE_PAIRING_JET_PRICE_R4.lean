import TOD6_OTHER_END_ACTUAL_CARTESIAN_NORMAL_DERIVATIVE_PRICE_R2
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Along one actual smooth boundary piece, differentiate the same
Cartesian pairing, retaining the metric derivative, the transported
field derivative, and the actual normal derivative separately. -/
theorem other_end_actual_cartesian_pairing_derivative_three_physical_prices
    (g : ℝ → Fin 3 → Fin 3 → ℝ) (u v : ℝ → Fin 3 → ℝ) (t : ℝ)
    (dg : Fin 3 → Fin 3 → ℝ) (du dv : Fin 3 → ℝ)
    (hDg : ∀ i j, HasDerivAt (fun s => g s i j) (dg i j) t)
    (hDu : ∀ i, HasDerivAt (fun s => u s i) (du i) t)
    (hDv : ∀ j, HasDerivAt (fun s => v s j) (dv j) t)
    (G U V G₁ U₁ V₁ : ℝ)
    (hG : ∀ i j, |g t i j| ≤ G) (hU : ∀ i, |u t i| ≤ U) (hV : ∀ j, |v t j| ≤ V)
    (hG₁ : ∀ i j, |dg i j| ≤ G₁) (hU₁ : ∀ i, |du i| ≤ U₁) (hV₁ : ∀ j, |dv j| ≤ V₁) :
    ∃ f', HasDerivAt (fun s => ∑ i, ∑ j, g s i j * u s i * v s j) f' t ∧
      |f'| ≤ 9*(G₁*U*V + G*U₁*V + G*U*V₁) := by
  let w := fun i j => (dg i j * u t i + g t i j * du i)*v t j + (g t i j * u t i)*dv j
  have hW (i j : Fin 3) : HasDerivAt (fun s => g s i j * u s i * v s j) (w i j) t := by
    have e := ((hDg i j).mul (hDu i)).mul (hDv j)
    exact e
  have hG0 := (abs_nonneg (g t (0:Fin 3) 0)).trans (hG 0 0)
  have hU0 := (abs_nonneg (u t (0:Fin 3))).trans (hU 0)
  have hU10 := (abs_nonneg (du (0:Fin 3))).trans (hU₁ 0)
  have hWb (i j : Fin 3) : |w i j| ≤ G₁*U*V + G*U₁*V + G*U*V₁ := by
    change |(dg i j * u t i + g t i j * du i)*v t j + (g t i j * u t i)*dv j| ≤ _
    rw [add_mul]
    have h1 : |dg i j*u t i*v t j| ≤ G₁*U*V := by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hG₁ i j) (hU i) (abs_nonneg _) ((abs_nonneg _).trans (hG₁ i j)))
        (hV j) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hG₁ i j)) hU0)
    have h2 : |g t i j*du i*v t j| ≤ G*U₁*V := by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hG i j) (hU₁ i) (abs_nonneg _) hG0)
        (hV j) (abs_nonneg _) (mul_nonneg hG0 hU10)
    have h3 : |g t i j*u t i*dv j| ≤ G*U*V₁ := by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hG i j) (hU i) (abs_nonneg _) hG0)
        (hV₁ j) (abs_nonneg _) (mul_nonneg hG0 hU0)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine ⟨∑ i, ∑ j, w i j,?_ ,?_⟩
  · exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hW i j))
  · calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |w i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (G₁*U*V + G*U₁*V + G*U*V₁) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hWb i j))
      _ = _ := by simp; ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_cartesian_pairing_derivative_three_physical_prices
