import integration_tod3.StationaryRankMetric
import Mathlib.Tactic.NoncommRing

/-! C30R (eq:sharp) and (eq:rank-time). The horizontal graph metric
uses the original T♭, not the transformed one-form primitive w,
so its exact positive rank-one inverse needs no period assumption. -/
namespace EMClassification.Tod4
open scoped BigOperators Matrix
open Tod3.StationaryTransform
noncomputable section

def sharpQ (ell f : ℝ) : ℝ := 1-ell*f
def sharpC (ell f : ℝ) : ℝ := ell*(2-ell*f)
def sharpNorm (g : R4) (T : V4) : ℝ := -(T ⬝ᵥ (g *ᵥ T))

def horizontalSharpBase (g : R4) (T : V4) (ell : ℝ) : R4 :=
  let f := sharpNorm g T
  let ξ := g *ᵥ T
  g - (sharpC ell f / (sharpQ ell f)^2) • rankTerm ξ ξ

def horizontalSharpMetric (g : R4) (T : V4) (ell A : ℝ) : R4 :=
  A • horizontalSharpBase g T ell

theorem sharpQc_identity (ell f : ℝ) : (sharpQ ell f)^2+f*sharpC ell f=1 := by
  unfold sharpQ sharpC
  ring

theorem sharp_parameters_positive (ell f : ℝ) (hl : 0 ≤ ell) (hl' : ell ≤ 1) (hf : f < 1) :
    0 < sharpQ ell f ∧ 0 ≤ sharpC ell f := by
  have h : ell*f < 1 := by
    by_cases h₀ : f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hl h₀).trans_lt zero_lt_one
    · exact (mul_le_of_le_one_left (le_of_lt (lt_of_not_ge h₀)) hl').trans_lt hf
  have h' : 0 ≤ 2-ell*f := by linarith only [h]
  exact ⟨sub_pos.mpr h,mul_nonneg hl h'⟩

theorem matrix_mul_rankTerm (g : R4) (u v : V4) :
    g*rankTerm u v=rankTerm (g *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply,rankTerm_slot,Matrix.mulVec, dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rankTerm_mul_matrix (g : R4) (u v : V4) :
    rankTerm u v*g=rankTerm u (v ᵥ* g) := by
  ext i j
  simp only [Matrix.mul_apply,rankTerm_slot,Matrix.vecMul, dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rankTerm_self_smul_left (a : ℝ) (u v : V4) :
    rankTerm (a • u) v = a • rankTerm u v := by
  ext i j
  simp only [rankTerm_slot,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem horizontalSharpBase_rightInverse (g : R4) (T : V4) (ell : ℝ)
    (hg : IsUnit g.det) (hSym : g.transpose = g) (hQ : sharpQ ell (sharpNorm g T) ≠ 0) :
    horizontalSharpBase g T ell * (g⁻¹ + sharpC ell (sharpNorm g T) • rankTerm T T) = 1 := by
  let ξ := g *ᵥ T
  let f := sharpNorm g T
  let q := sharpQ ell f
  let c := sharpC ell f
  have hqc : q^2+f*c=1 := sharpQc_identity ell f
  have hInv : g⁻¹ *ᵥ ξ = T := by
    show g⁻¹ *ᵥ (g *ᵥ T) = T
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec]
  have hgInvSym : (g⁻¹).transpose = g⁻¹ := by rw [Matrix.transpose_nonsing_inv,hSym]
  have hξ : ξ ᵥ* g⁻¹ = T := by
    rw [← Matrix.mulVec_transpose, hgInvSym, hInv]
  have hDot : ∑ k : Ix4, ξ k*T k = -f := by
    unfold f sharpNorm dotProduct
    rw [neg_neg]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  change (g - (c/q^2) • rankTerm ξ ξ) * (g⁻¹+c • rankTerm T T)=_
  rw [sub_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_nonsing_inv g hg,matrix_mul_rankTerm,rankTerm_mul_matrix,hξ]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rankTerm_slot]
  rw [rankTerm_comp,hDot]
  have hc : c - c/q^2 + (c/q^2)*c*f = 0 := by
    field_simp [show q ≠ 0 from hQ]
    linear_combination c*hqc
  linear_combination (ξ i*T j)*hc

theorem horizontalSharp_scaled_inverse (g : R4) (T : V4) (ell A : ℝ)
    (hg : IsUnit g.det) (hSym : g.transpose = g) (hA : A ≠ 0)
    (hQ : sharpQ ell (sharpNorm g T) ≠ 0) :
    A • (horizontalSharpMetric g T ell A)⁻¹ =
      g⁻¹+sharpC ell (sharpNorm g T) • rankTerm T T := by
  let Q := g⁻¹+sharpC ell (sharpNorm g T) • rankTerm T T
  have h : horizontalSharpMetric g T ell A * (A⁻¹ • Q) = 1 := by
    unfold horizontalSharpMetric
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hA,one_smul]
    exact horizontalSharpBase_rightInverse g T ell hg hSym hQ
  rw [Matrix.inv_eq_right_inv h,smul_smul,mul_inv_cancel₀ hA,one_smul]

theorem rankTerm_covector_pair (T α : V4) :
    α ⬝ᵥ (rankTerm T T *ᵥ α) = (α ⬝ᵥ T)^2 := by
  unfold dotProduct
  simp only [Matrix.mulVec, dotProduct, rankTerm_slot,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horizontalSharp_rank_time_same_graph
    (g : R4) (T α : V4) (ell μ A B : ℝ)
    (hg : IsUnit g.det) (hSym : g.transpose = g)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hQ : sharpQ ell (sharpNorm g T) ≠ 0) (hQ' : sharpQ μ (sharpNorm g T) ≠ 0)
    (hn : α ⬝ᵥ T = 1) :
    α ⬝ᵥ ((B • (horizontalSharpMetric g T μ B)⁻¹) *ᵥ α) =
      α ⬝ᵥ ((A • (horizontalSharpMetric g T ell A)⁻¹) *ᵥ α) +
        sharpC μ (sharpNorm g T)-sharpC ell (sharpNorm g T) := by
  rw [horizontalSharp_scaled_inverse g T ell A hg hSym hA hQ,
      horizontalSharp_scaled_inverse g T μ B hg hSym hB hQ']
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec, dotProduct_add,dotProduct_smul,
    rankTerm_covector_pair, hn, one_pow]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.sharp_parameters_positive
#print axioms EMClassification.Tod4.horizontalSharp_scaled_inverse
#print axioms EMClassification.Tod4.horizontalSharp_rank_time_same_graph