import C30RSeat03CornerMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix ContDiff
namespace EMClassification.Tod4
noncomputable section
abbrev C30RCornerCoord := Ix4→ℝ
abbrev C30RCornerSlots := Ix4→Ix4→ℝ

/-- Actual normal coordinates in the chart centered at a physical angular point (y₁,y₂),
with ρ=e*r, angular scale e, and unscaled stationary time. -/
def c30rCornerScaledMap (κ y₁ y₂ e : ℝ) (z : C30RCornerCoord) : C30RCornerCoord :=
  ![e*z 1*Real.sinh (κ*z 0),e*z 1*Real.cosh (κ*z 0),y₁+e*z 2,y₂+e*z 3]

def c30rCornerScaledFrame (κ : ℝ) (z : C30RCornerCoord) : Matrix Ix4 Ix4 ℝ :=
  !![κ*z 1*Real.cosh (κ*z 0),Real.sinh (κ*z 0),0,0;
     κ*z 1*Real.sinh (κ*z 0),Real.cosh (κ*z 0),0,0; 0,0,1,0; 0,0,0,1]

def c30rCornerScaledMetric (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ)
    (κ y₁ y₂ e : ℝ) (z : C30RCornerCoord) : Matrix Ix4 Ix4 ℝ :=
  let F := c30rCornerScaledFrame κ z
  F.transpose * G (c30rCornerScaledMap κ y₁ y₂ e z) * F

/-- Full directional derivative of the actual normal coordinate change.
The frame in the rescaled metric is (1/e)Dψ_e when e>0. -/
theorem c30r_true_normal_chart_rescaling_differentiates_to_the_stated_frame
    (κ y₁ y₂ e : ℝ) (z v : C30RCornerCoord) (i : Ix4) :
    HasDerivAt (fun t:ℝ=>c30rCornerScaledMap κ y₁ y₂ e (fun j=>z j+t*v j) i)
      (e*((c30rCornerScaledFrame κ z)*ᵥ v) i) 0 := by
  have d (j : Ix4) : HasDerivAt (fun t:ℝ=>z j+t*v j) (v j) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (z j))
  have u := (d 0).const_mul κ
  have u0 : κ*(z 0+(0:ℝ)*v 0)=κ*z 0 := by ring
  have s := (Real.hasDerivAt_sinh _).comp 0 u
  have c := (Real.hasDerivAt_cosh _).comp 0 u
  fin_cases i
  · convert ((d 1).const_mul e).mul s using 1
    · rfl
    · simp [c30rCornerScaledFrame,Matrix.mulVec, dotProduct, Fin.sum_univ_four];ring
  · convert ((d 1).const_mul e).mul c using 1
    · rfl
    · simp [c30rCornerScaledFrame,Matrix.mulVec, dotProduct, Fin.sum_univ_four];ring
  · convert ((d 2).const_mul e).const_add y₁ using 1 <;>
      simp [c30rCornerScaledMap,c30rCornerScaledFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · convert ((d 3).const_mul e).const_add y₂ using 1 <;>
      simp [c30rCornerScaledMap,c30rCornerScaledFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

/-- At e=0 the very same desingularized covariant family reads the true
zero-section normal and angular values.  The nonconstant boost cancels exactly. -/
theorem c30r_zero_scale_of_true_regular_metric_is_the_Rindler_tensor
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ C : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h) (z : C30RCornerCoord) :
    c30rCornerScaledMetric G κ y₁ y₂ 0 z=c30rRindlerCov C κ (z 1) h := by
  unfold c30rCornerScaledMetric
  have base : c30rCornerScaledMap κ y₁ y₂ 0 z=![0,0,y₁,y₂] := by
    simp [c30rCornerScaledMap]
  rw [base,trace]
  have H := Real.cosh_sq_sub_sinh_sq (κ*z 0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,c30rCornerScaledFrame,c30rRindlerCov] <;>
    first | ring1 | linear_combination (C*κ^2*(z 1)^2)*H | linear_combination (-C*κ^2*(z 1)^2)*H
          | linear_combination C*H | linear_combination (-C)*H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_true_normal_chart_rescaling_differentiates_to_the_stated_frame
#print axioms EMClassification.Tod4.c30r_zero_scale_of_true_regular_metric_is_the_Rindler_tensor
