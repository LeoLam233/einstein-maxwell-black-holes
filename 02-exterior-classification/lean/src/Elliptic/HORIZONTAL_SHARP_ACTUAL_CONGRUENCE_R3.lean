import TOD4_HORIZONTAL_SHARP_INVERSE_R3
import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2

/-! C30R §8.1: the true graph metric g# is a positive rank
congruence of the original Lorentz metric and every original timelike
direction remains timelike. No local Maxwell primitive is used. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped Matrix BigOperators
noncomputable section

def horizontalSharpRankMap (g : R4) (T : V4) (ell : ℝ) : R4 :=
  actualRankA T ((-ell) • (g *ᵥ T)) (sharpQ ell (sharpNorm g T))

theorem horizontalSharp_rank_det (g : R4) (T : V4) (ell : ℝ)
    (hQ : sharpQ ell (sharpNorm g T)≠0) :
    (horizontalSharpRankMap g T ell).det=(sharpQ ell (sharpNorm g T))⁻¹ := by
  unfold horizontalSharpRankMap
  rw [←one_div]
  apply actual_rank_det T _ _ hQ
  simp only [Pi.smul_apply,smul_eq_mul,sharpQ]
  unfold sharpNorm dotProduct
  have H : (∑ i : Ix4,T i*((-ell)*(g *ᵥ T) i))=
      (-ell)*(∑ i : Ix4,T i*(g *ᵥ T) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H]
  ring

theorem horizontalSharp_base_directional_square (g : R4) (T u : V4) (ell : ℝ) :
    frameTwoEval (horizontalSharpBase g T ell) u u =
      frameTwoEval g u u -
        (sharpC ell (sharpNorm g T)/(sharpQ ell (sharpNorm g T))^2)*(u ⬝ᵥ (g *ᵥ T))^2 := by
  unfold horizontalSharpBase frameTwoEval
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,rankTerm_covector_pair]
  rfl

theorem horizontalSharp_original_timelike_preserved (g : R4) (T u : V4) (ell A : ℝ)
    (hA : 0<A) (hl : 0≤ell) (hl' : ell≤1) (hf : sharpNorm g T<1)
    (hU : frameTwoEval g u u<0) : frameTwoEval (horizontalSharpMetric g T ell A) u u<0 := by
  have hC := (sharp_parameters_positive ell _ hl hl' hf).2
  have hSub : 0≤(sharpC ell (sharpNorm g T)/(sharpQ ell (sharpNorm g T))^2)*(u ⬝ᵥ (g *ᵥ T))^2 :=
    mul_nonneg (div_nonneg hC (sq_nonneg _)) (sq_nonneg _)
  have hB := horizontalSharp_base_directional_square g T u ell
  have l : frameTwoEval (horizontalSharpBase g T ell) u u<0 := by linarith only [hB,hSub,hU]
  unfold horizontalSharpMetric frameTwoEval at *
  rw [Matrix.smul_mulVec,dotProduct_smul]
  exact mul_neg_of_pos_of_neg hA l

theorem horizontalSharp_frame_symmetry (g : R4) (hG : g.transpose=g) (u v : V4) :
    frameTwoEval g u v=frameTwoEval g v u := by
  simp only [frameTwoEval_read]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun A : R4=>A i j) hG
  change g j i=g i j at h
  rw [h]
  ring

theorem horizontalSharp_rankMap_eval (g : R4) (T u : V4) (ell : ℝ) :
    horizontalSharpRankMap g T ell *ᵥ u=u+((-ell/(sharpQ ell (sharpNorm g T)))*
      (u ⬝ᵥ (g *ᵥ T))) • T := by
  unfold horizontalSharpRankMap
  rw [actualHorizontalRank_mulVec]
  have hSum : (∑ i : Ix4, ((-ell) • (g *ᵥ T)) i*u i)=(-ell)*(u ⬝ᵥ (g *ᵥ T)) := by
    simp only [Pi.smul_apply,smul_eq_mul,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum,div_mul_eq_mul_div]

theorem horizontalSharp_metric_real_congruence (g : R4) (hG : g.transpose=g)
    (T : V4) (ell : ℝ) (hQ : sharpQ ell (sharpNorm g T)≠0) :
    horizontalSharpBase g T ell =
      (horizontalSharpRankMap g T ell).transpose*g*horizontalSharpRankMap g T ell := by
  let W := horizontalSharpRankMap g T ell
  let f := sharpNorm g T
  let q := sharpQ ell f
  let ξ := g *ᵥ T
  apply Matrix.ext
  intro i j
  let u := frameUnit i
  let v := frameUnit j
  rw [←frameTwoEval_axes (horizontalSharpBase g T ell) i j,
      ←frameTwoEval_axes ((horizontalSharpRankMap g T ell).transpose*g*horizontalSharpRankMap g T ell) i j,
      frameTwoEval_pull]
  change frameTwoEval (horizontalSharpBase g T ell) u v=frameTwoEval g (W *ᵥ u) (W *ᵥ v)
  have hp := horizontalSharp_rankMap_eval g T u ell
  have hq := horizontalSharp_rankMap_eval g T v ell
  change W *ᵥ u=u+((-ell/q)*(u ⬝ᵥ ξ)) • T at hp
  change W *ᵥ v=v+((-ell/q)*(v ⬝ᵥ ξ)) • T at hq
  rw [hp,hq,frameTwoEval_add_right,frameTwoEval_smul_right,
    frameTwoEval_add_left,frameTwoEval_smul_left,frameTwoEval_add_left,frameTwoEval_smul_left,
    horizontalSharp_frame_symmetry g hG T v]
  have hu : frameTwoEval g u T=u ⬝ᵥ ξ := rfl
  have hv : frameTwoEval g v T=v ⬝ᵥ ξ := rfl
  have hT : frameTwoEval g T T= -f := (neg_neg _).symm
  rw [hu,hv,hT]
  unfold horizontalSharpBase frameTwoEval
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul]
  have hVec : rankTerm ξ ξ *ᵥ v = (ξ ⬝ᵥ v) • ξ := by
    funext k
    simp only [Matrix.mulVec,dotProduct,rankTerm_slot,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hR : u ⬝ᵥ (rankTerm ξ ξ *ᵥ v)=(u ⬝ᵥ ξ)*(v ⬝ᵥ ξ) := by
    rw [hVec,dotProduct_smul,smul_eq_mul,dotProduct_comm ξ v,mul_comm]
  change u ⬝ᵥ (g *ᵥ v)-sharpC ell f/q^2*(u ⬝ᵥ (rankTerm ξ ξ *ᵥ v))=_
  rw [hR]
  have hF : sharpC ell f = 2*ell*q+ell^2*f := by unfold q sharpQ sharpC; ring
  rw [hF]
  have hn : q≠0 := hQ
  field_simp [hn]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalSharp_rank_det
#print axioms EMClassification.Tod4.horizontalSharp_original_timelike_preserved
#print axioms EMClassification.Tod4.horizontalSharp_metric_real_congruence