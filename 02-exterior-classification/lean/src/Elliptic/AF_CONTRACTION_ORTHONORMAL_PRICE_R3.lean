import TOD2_NORM_ORIGINAL_CUT_TENSOR_BACKREAD_R5

/-! Quantitative contraction budget in the actual AF frame:
the differential of the same cut, the actual generator and the
same bilinear field all use the same physical Gram matrix. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section

theorem originalEndCovector_axis_price (L : SpaceModel →L[ℝ] ℝ) (T : ℝ)
    (hT : ∀ i : Ix3,|L (endUnitAxis i)| ≤ T) (v : SpaceModel) :
    |L v| ≤ 3*T*‖v‖ := by
  have hC : 0 ≤ T := (abs_nonneg _).trans (hT 0)
  conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Ix3, ‖v‖*T := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      exact mul_le_mul hv (hT i) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

theorem originalEndMetric_same_dual_unit_price (H : Matrix Ix3 Ix3 ℝ)
    (hH : ∀ i j,|H i j| ≤ 2) (u v : SpaceModel) (hu : ‖u‖≤2) (hv : ‖v‖≤1) :
    |endMatrixPair H u v| ≤ 36 := by
  calc
    _ ≤ 9 * 2 * ‖u‖ * ‖v‖ := endMatrixPair_bound hH u v
    _ ≤ 9*2*2*1 := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
     hv (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem actualFrame_bilinear_uniform_price
    (G B : Cov2) (x : SpaceTimeModel) (e : Ix4 → SpaceTimeModel)
    (hOrth : ∀ a b,chartB G x (e a) (e b)=normDFrame a b)
    (T W : SpaceTimeModel) (C R : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i,|chartB G x (e i) T| ≤ C)
    (hW : ∀ i,|chartB G x (e i) W| ≤ C)
    (hB : ∀ i j,|chartB B x (e i) (e j)| ≤ R) :
    |chartB B x T W| ≤ (4*C)^2*R := by
  let a := fun i => normFrameSign i*chartB G x (e i) T
  let b := fun i => normFrameSign i*chartB G x (e i) W
  have s (i : Ix4) : |normFrameSign i| = 1 := by unfold normFrameSign; split <;> norm_num
  have ha (i : Ix4) : |a i|≤C := by simpa only [a,abs_mul,s,one_mul] using hT i
  have hb (i : Ix4) : |b i|≤C := by simpa only [b,abs_mul,s,one_mul] using hW i
  exact norm_actual_covariant_bilinear_price_of_expansions (chartB B x) e T W a b
    (norm_actual_orthonormal_frame_same_metric_expand G x e hOrth T)
    (norm_actual_orthonormal_frame_same_metric_expand G x e hOrth W) C R hC ha hb hB

theorem originalEndCovector_norm_of_unitBall
    (L : SpaceModel →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, ‖u‖≤1 → |L u|≤C) : ‖L‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  by_cases hx : x=0
  · simp [hx]
  have hp : 0<‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hx' : ‖x‖ • u = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hf := mul_le_mul_of_nonneg_left (h u hu.le) hp.le
  calc
    ‖L x‖ = ‖L (‖x‖ • u)‖ := by rw [hx']
    _ = ‖x‖*|L u| := by
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le,Real.norm_eq_abs]
    _ ≤ C * ‖x‖ := by simpa only [mul_comm] using hf

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalEndCovector_axis_price
#print axioms EMClassification.Tod4.originalEndMetric_same_dual_unit_price
#print axioms EMClassification.Tod4.actualFrame_bilinear_uniform_price
#print axioms EMClassification.Tod4.originalEndCovector_norm_of_unitBall