import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TOD2_NORM_ACTUAL_CONTDIFF_FINITE_SUM

/-! Hodge coefficient is a smooth function of the actual
Lorentzian metric near the fixed null phase. Keep it
linear in the actual input two-form (dT here). -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2750000

def normActualHodgeCoefficient (G : FourMatrix) (i j a b : Ix4) : ℝ :=
  (Real.sqrt (-G.det)/2)*(∑k:Ix4,∑l:Ix4,leviCivita i j k l*(G⁻¹) k a*(G⁻¹) l b)

theorem norm_actual_hodge_coefficient_smooth_on_negative_determinant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (G : E→FourMatrix)
    (reg : ∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) S)
    (neg : ∀x∈S,(G x).det<0) (i j a b : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>normActualHodgeCoefficient (G x) i j a b) S := by
  have I (u v:Ix4) := actualMatrix_inverse_coefficient_contDiffOn S G reg
    (fun x hx=>(neg x hx).ne) u v
  have V : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (-(G x).det)/2) S :=
    ((actualMatrix_det_contDiffOn S G reg).neg.sqrt (fun x hx=>(neg_pos.mpr (neg x hx)).ne')).div_const 2
  have S₁ (k:Ix4) : ContDiffOn ℝ ∞
      (fun x=>∑l:Ix4,leviCivita i j k l*((G x)⁻¹) k a*((G x)⁻¹) l b) S := by
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun l _=>(contDiffOn_const.mul (I k a)).mul (I l b))
  unfold normActualHodgeCoefficient
  refine V.mul (norm_actual_contDiffOn_finite_sum S Finset.univ _ ?_)
  intro k _
  exact S₁ k

theorem norm_actual_hodge_same_input_two_form_linear_coefficients
    (G F : FourMatrix) (i j : Ix4) :
    physicalPointDual G F 1 i j=∑a:Ix4,∑b:Ix4,normActualHodgeCoefficient G i j a b*F a b := by
  unfold physicalPointDual signedHodgeMatrix normActualHodgeCoefficient
  simp only [one_mul,Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_hodge_coefficient_smooth_on_negative_determinant
#print axioms EMClassification.norm_actual_hodge_same_input_two_form_linear_coefficients
