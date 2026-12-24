import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EMClassification

/-- The exact cancellation for the transverse Maxwell components in
the orthonormal (n,Y,e1,e2) frame of the putative null end. -/
theorem killingTail_transverse_maxwell (N β f : ℝ) (h : N^2-β^2=f) (hp : 0 < N+β)
    (u v : ℂ) :
    ((N : ℂ)*u-Complex.I*β*v)+Complex.I*((N : ℂ)*v+Complex.I*β*u) =
      ((f/(N+β) : ℝ) : ℂ)*(u+Complex.I*v) := by
  have hN : N-β = f/(N+β) := by
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [h]
  have hC : (N : ℂ)-β = ((f/(N+β) : ℝ) : ℂ) := by rw [← Complex.ofReal_sub,hN]
  rw [← hC]
  rw [show Complex.I * ((N : ℂ)*v+Complex.I*β*u) =
    Complex.I*((N : ℂ)*v) + (Complex.I*Complex.I)*β*u by ring,Complex.I_mul_I]
  ring

/-- This is the factor and sign in the integrated transverse
Cauchy–Riemann defect. Combining it with the local twist equation
uses precisely one half of the (12) component of dω. -/
theorem killingTail_transverse_defect_normSq (p q : ℂ) :
    Complex.normSq (p+Complex.I*q) =
      Complex.normSq p + Complex.normSq q - 2*(star p*q).im := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,Complex.star_def]
  ring

end EMClassification
#print axioms EMClassification.killingTail_transverse_maxwell
#print axioms EMClassification.killingTail_transverse_defect_normSq
