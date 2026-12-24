import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Exact Taylor arithmetic for the original Gaussian-null Ricci
and Maxwell variations. The vanishing order proof is about actual
smooth functions on a true radial chart, not independent formal
lists of coefficients. -/
namespace EMClassification.WedgeEdge
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualTaylorReal (m:ℕ) (f:ℝ→ℝ) : ℝ :=
  iteratedDeriv m f 0/(m.factorial:ℝ)

theorem gnc_actual_product_has_no_lower_Taylor_orders
    (f g:ℝ→ℝ) (p q m:ℕ) (M:m<p+q)
    (F:ContDiffAt ℝ m f 0) (G:ContDiffAt ℝ m g 0)
    (u:∀ i<p,iteratedDeriv i f 0=0) (v:∀ i<q,iteratedDeriv i g 0=0) :
    iteratedDeriv m (f*g) 0=0 := by
  rw [iteratedDeriv_mul F G]
  apply Finset.sum_eq_zero
  intro i hi
  have I := Finset.mem_range.mp hi
  have e : i<p∨m-i<q := by omega
  rcases e with h|h
  · rw [u i h,mul_zero,zero_mul]
  · rw [v (m-i) h,mul_zero]

theorem gnc_actual_product_at_first_paid_Taylor_order
    (f g:ℝ→ℝ) (p q:ℕ)
    (F:ContDiffAt ℝ (p+q:ℕ) f 0) (G:ContDiffAt ℝ (p+q:ℕ) g 0)
    (u:∀ i<p,iteratedDeriv i f 0=0) (v:∀ i<q,iteratedDeriv i g 0=0) :
    gncActualTaylorReal (p+q) (f*g)=gncActualTaylorReal p f*gncActualTaylorReal q g := by
  unfold gncActualTaylorReal
  rw [iteratedDeriv_mul F G]
  rw [Finset.sum_eq_single p]
  · rw [Nat.add_sub_cancel_left]
    have Z : (((p+q).choose p:ℕ):ℝ)*(p.factorial:ℝ)*(q.factorial:ℝ)=((p+q).factorial:ℝ) := by
      exact_mod_cast (show (p+q).choose p*p.factorial*q.factorial=(p+q).factorial from by
        simpa only [Nat.add_sub_cancel_left] using
          (Nat.choose_mul_factorial_mul_factorial (n:=p+q) (k:=p) (by omega)))
    have F₀ : (p.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have G₀ : (q.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have M₀ : ((p+q).factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [F₀,G₀,M₀]
    rw [←Z]
    ring
  · intro i hi ne
    have I := Finset.mem_range.mp hi
    have e : i<p∨p+q-i<q := by omega
    rcases e with h|h
    · rw [u i h,mul_zero,zero_mul]
    · rw [v (p+q-i) h,mul_zero]
  · intro no
    exact (no (Finset.mem_range.mpr (by omega))).elim

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_product_has_no_lower_Taylor_orders
#print axioms EMClassification.WedgeEdge.gnc_actual_product_at_first_paid_Taylor_order
