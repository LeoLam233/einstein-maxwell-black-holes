import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! A return fixing one point of a Riemannian label surface fixes
the nonzero stationary tangent there; its orthogonal differential
squares to identity. This includes the orientation reversal case. -/
namespace EMClassification.WedgeEdge
noncomputable section
set_option autoImplicit false

theorem original_surface_return_square_at_nonzero_generator
    (a b c d x y:ℝ)
    (A:a^2+c^2=1) (D:b^2+d^2=1) (B:a*b+c*d=0)
    (X:a*x+b*y=x) (Y:c*x+d*y=y) (v:x≠0 ∨ y≠0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
    M*M=1 := by
  let k := (a-1)*(d-1)-b*c
  have Kx : k*x=0 := by
    unfold k
    linear_combination (d-1)*X-b*Y
  have Ky : k*y=0 := by
    unfold k
    linear_combination (a-1)*Y-c*X
  have K : k=0 := v.elim
    (fun h=>(mul_eq_zero.mp Kx).resolve_right h)
    (fun h=>(mul_eq_zero.mp Ky).resolve_right h)
  have T : a+d=a*d-b*c+1 := by
    unfold k at K
    linear_combination -K
  have Det : (a*d-b*c)^2=1 := by
    calc
      _=(a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2 := by ring
      _=1 := by simp [A,D,B]
  have cases : a*d-b*c=1 ∨ a*d-b*c= -1 := by
    have f : (a*d-b*c-1)*(a*d-b*c+1)=0 := by linear_combination Det
    rcases mul_eq_zero.mp f with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  rcases cases with Q|Q
  · have a1 : a≤1 := by nlinarith [sq_nonneg c]
    have d1 : d≤1 := by nlinarith [sq_nonneg b]
    have A1 : a=1 := by linarith only [T,Q,a1,d1]
    have D1 : d=1 := by linarith only [T,Q,A1]
    have C0 : c=0 := by
      by_contra hc
      nlinarith only [A,A1,sq_pos_of_ne_zero hc]
    have B0 : b=0 := by
      by_contra hb
      nlinarith only [D,D1,sq_pos_of_ne_zero hb]
    rw [A1,D1,C0,B0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.one_apply]
  · have T0 : a+d=0 := by linarith only [T,Q]
    have R₀ : a*a+b*c=1 := by linear_combination a*T0-Q
    have R₁ : a*b+b*d=0 := by linear_combination b*T0
    have R₂ : c*a+d*c=0 := by linear_combination c*T0
    have R₃ : c*b+d*d=1 := by linear_combination d*T0-Q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;>
      first | exact R₀ | exact R₁ | exact R₂ | exact R₃

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_surface_return_square_at_nonzero_generator
