import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section

theorem horizon_nonzero_null_meets_spacelike_frame
    (B : ChartBilinear) (n k : SpaceTimeModel) (E : Fin 3 → SpaceTimeModel)
    (hN : B n n < 0) (hNE : ∀ i, B n (E i) = 0)
    (hEE : ∀ i j, B (E i) (E j) = if i=j then 1 else 0)
    (c : ℝ) (d : Fin 3 → ℝ) (hExpand : k = c • n + ∑ i,d i • E i)
    (hK : k ≠ 0) (hNull : B k k = 0) :
    ∃ i, B k (E i) ≠ 0 := by
  by_contra! h
  have hd (j : Fin 3) : d j = 0 := by
    have h0 := h j
    rw [hExpand,map_add,add_apply,map_smul,smul_apply,hNE,smul_zero,zero_add,map_sum,sum_apply] at h0
    simpa only [map_smul,smul_apply,smul_eq_mul,hEE,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h0
  have hkEq : k = c • n := by
    rw [hExpand]
    simp [hd]
  have hc : c ≠ 0 := by
    intro hz
    exact hK (hkEq.trans (by rw [hz,zero_smul]))
  rw [hkEq] at hNull
  simp only [map_smul,smul_apply,smul_eq_mul] at hNull
  have hNeg : c*c*(B n n) < 0 := mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) hN
  apply (ne_of_lt hNeg)
  linear_combination hNull

end
end EMClassification
#print axioms EMClassification.horizon_nonzero_null_meets_spacelike_frame
