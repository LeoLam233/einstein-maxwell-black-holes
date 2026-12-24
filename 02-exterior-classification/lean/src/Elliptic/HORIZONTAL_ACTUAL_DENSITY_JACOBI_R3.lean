import TOD4_HORIZONTAL_CONTACT_ACTUAL_GRADIENT_READ_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Genuine three-dimensional volume derivative. Factor the
same metric at the evaluation point, then differentiate its
normalized determinant at the identity. -/
namespace EMClassification.Tod4
open Set Function Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualHorizontal_det_three_at_identity
    (A : ℝ→Matrix Ix3 Ix3 ℝ) (D : Matrix Ix3 Ix3 ℝ)
    (h0 : A 0=1) (hD : ∀ i j,HasDerivAt (fun t=>A t i j) (D i j) 0) :
    HasDerivAt (fun t=>(A t).det) (∑ i : Ix3,D i i) 0 := by
  have triple (i j k l m n : Ix3) := ((hD i j).mul (hD k l)).mul (hD m n)
  have P := ((((triple 0 0 1 1 2 2).sub (triple 0 0 1 2 2 1)).sub
    (triple 0 1 1 0 2 2)).add (triple 0 1 1 2 2 0)).add (triple 0 2 1 0 2 1) |>.sub
      (triple 0 2 1 1 2 0)
  have E : (fun t=>(A t).det)=
      (fun t=>A t 0 0*A t 1 1*A t 2 2-A t 0 0*A t 1 2*A t 2 1-
        A t 0 1*A t 1 0*A t 2 2+A t 0 1*A t 1 2*A t 2 0+
        A t 0 2*A t 1 0*A t 2 1-A t 0 2*A t 1 1*A t 2 0) := by
    funext t
    exact Matrix.det_fin_three (A t)
  rw [E]
  apply P.congr_deriv
  simp only [Pi.mul_apply,h0,Fin.sum_univ_three]
  norm_num [Matrix.one_apply]

theorem actualHorizontal_det_three_Jacobi
    (A : ℝ→Matrix Ix3 Ix3 ℝ) (D : Matrix Ix3 Ix3 ℝ)
    (h0 : IsUnit (A 0).det) (hD : ∀ i j,HasDerivAt (fun t=>A t i j) (D i j) 0) :
    HasDerivAt (fun t=>(A t).det)
      ((A 0).det*(∑ i : Ix3,((A 0)⁻¹*D) i i)) 0 := by
  let B := fun t=>(A 0)⁻¹*A t
  have hB : B 0=1 := Matrix.nonsing_inv_mul _ h0
  have bD (i j : Ix3) : HasDerivAt (fun t=>B t i j) (((A 0)⁻¹*D) i j) 0 := by
    simp only [B,Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun k _=>(hD k j).const_mul ((A 0)⁻¹ i k))
  have P := (actualHorizontal_det_three_at_identity B ((A 0)⁻¹*D) hB bD).const_mul (A 0).det
  have r (t : ℝ) : (A 0).det*(B t).det=(A t).det := by
    rw [←Matrix.det_mul]
    change ((A 0)*((A 0)⁻¹*A t)).det=(A t).det
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h0,Matrix.one_mul]
  rwa [funext r] at P

theorem actualHorizontal_density_three_Jacobi
    (A : ℝ→Matrix Ix3 Ix3 ℝ) (D : Matrix Ix3 Ix3 ℝ)
    (h0 : 0<(A 0).det) (hD : ∀ i j,HasDerivAt (fun t=>A t i j) (D i j) 0) :
    HasDerivAt (fun t=>Real.sqrt (A t).det)
      ((Real.sqrt (A 0).det/2)*(∑ i : Ix3,((A 0)⁻¹*D) i i)) 0 := by
  have P := (actualHorizontal_det_three_Jacobi A D (isUnit_iff_ne_zero.mpr h0.ne') hD).sqrt h0.ne'
  apply P.congr_deriv
  let ρ := Real.sqrt (A 0).det
  have hρ := Real.sqrt_pos.2 h0
  change ((A 0).det*(∑ i : Ix3,((A 0)⁻¹*D) i i))/(2*ρ)=
    (ρ/2)*(∑ i : Ix3,((A 0)⁻¹*D) i i)
  rw [←Real.sq_sqrt h0.le]
  change (ρ^2*(∑ i : Ix3,((A 0)⁻¹*D) i i))/(2*ρ)=
    (ρ/2)*(∑ i : Ix3,((A 0)⁻¹*D) i i)
  field_simp [hρ.ne']

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_det_three_at_identity
#print axioms EMClassification.Tod4.actualHorizontal_det_three_Jacobi
#print axioms EMClassification.Tod4.actualHorizontal_density_three_Jacobi