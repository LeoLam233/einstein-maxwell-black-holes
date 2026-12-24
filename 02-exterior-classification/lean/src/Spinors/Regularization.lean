import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L4890–4908, L4923–4926, L4985–4989. The true
positive regularized fourth root, including at zero spinor. -/
namespace EMClassification.Tod3.SpinRegularization

noncomputable section

def f (U τ : ℝ) : ℝ := Real.sqrt (Real.sqrt (U+τ^2))

theorem source_f_positive {U τ : ℝ} (u : 0 ≤ U) (t : 0 < τ) : 0 < f U τ :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos t]))

theorem source_f_square {U τ : ℝ} :
    (f U τ)^2 = Real.sqrt (U+τ^2) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem source_f_fourth {U τ : ℝ} (u : 0 ≤ U) : (f U τ)^4 = U+τ^2 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,source_f_square,
    Real.sq_sqrt (add_nonneg u (sq_nonneg τ))]

theorem source_regularization_bounds {U τ : ℝ} (u : 0 ≤ U) (t : 0 < τ) :
    τ ≤ (f U τ)^2 ∧
    1/(f U τ)^2 ≤ 1/τ ∧
    (f U τ)^2-U/(f U τ)^2 = τ^2/(f U τ)^2 ∧
    0 ≤ (f U τ)^2-U/(f U τ)^2 ∧ (f U τ)^2-U/(f U τ)^2 ≤ τ := by
  have p : 0 < (f U τ)^2 := sq_pos_of_pos (source_f_positive u t)
  have s : τ ≤ (f U τ)^2 := by
    rw [source_f_square]
    calc
      τ = Real.sqrt (τ^2) := (Real.sqrt_sq t.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left u)
  have E : (f U τ)^2-U/(f U τ)^2 = τ^2/(f U τ)^2 := by
    apply (eq_div_iff p.ne').2
    rw [sub_mul,div_mul_cancel₀ _ p.ne']
    nlinarith only [source_f_fourth (τ:=τ) u]
  refine ⟨s,one_div_le_one_div_of_le t s,E,?_,?_⟩
  · rw [E]
    exact div_nonneg (sq_nonneg _) p.le
  · rw [E]
    apply (div_le_iff₀ p).2
    simpa [pow_two] using mul_le_mul_of_nonneg_left s t.le

/-- Here `dU` and `dτ` are the same test's derivatives in any one
coordinate direction. -/
theorem source_regularization_derivative {U τ : ℝ → ℝ} {dU dτ x : ℝ}
    (du : HasDerivAt U dU x) (dt : HasDerivAt τ dτ x)
    (up : 0 ≤ U x) (tp : 0 < τ x) :
    HasDerivAt (fun y => f (U y) (τ y))
      ((dU+2*τ x*dτ)/(4*(f (U x) (τ x))^3)) x := by
  have P : 0 < U x + τ x^2 := by nlinarith [sq_pos_of_pos tp]
  have dsum : HasDerivAt (fun y => U y+τ y^2) (dU+2*τ x*dτ) x := by
    convert du.add (dt.pow 2) using 1; norm_num
  have D := HasDerivAt.sqrt (HasDerivAt.sqrt dsum P.ne') (Real.sqrt_pos.2 P).ne'
  change HasDerivAt (fun y => f (U y) (τ y))
    (((dU+2*τ x*dτ)/(2*Real.sqrt (U x+τ x^2)))/(2*f (U x) (τ x))) x at D
  convert D using 1
  have q : 0 < f (U x) (τ x) := source_f_positive up tp
  rw [←source_f_square (U:=U x) (τ:=τ x)]
  change (dU + 2 * τ x * dτ) / (4 * f (U x) (τ x)^3) =
    ((dU + 2 * τ x * dτ) / (2 * f (U x) (τ x)^2)) /
      (2 * f (U x) (τ x))
  field_simp [q.ne']; ring

theorem source_log_derivative {U τ : ℝ → ℝ} {dU dτ x : ℝ}
    (du : HasDerivAt U dU x) (dt : HasDerivAt τ dτ x)
    (up : 0 ≤ U x) (tp : 0 < τ x) :
    HasDerivAt (fun y => Real.log (f (U y) (τ y)))
      ((dU+2*τ x*dτ)/(4*(U x+τ x^2))) x := by
  have q := source_f_positive up tp
  have d := (source_regularization_derivative du dt up tp).log q.ne'
  convert d using 1
  rw [←source_f_fourth (τ:=τ x) up]
  field_simp [q.ne']

#print axioms source_f_fourth
#print axioms source_regularization_bounds
#print axioms source_regularization_derivative
#print axioms source_log_derivative

end
end EMClassification.Tod3.SpinRegularization
