import TOD4_STATIONARY_END_TIME_SOFT_MATCH
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The same invariant log radius of each physical end permits
a long slow interpolation of two actual time offsets. The
derivative estimate is in the genuine covector norm. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

def actualStationaryEndTimeOffset (x L v₀ v₁ y : ℝ) : ℝ :=
  v₀+(v₁-v₀)*Real.smoothTransition ((y-x)/L)

theorem actualStationary_end_time_offset_smooth (x L v₀ v₁ : ℝ) :
    ContDiff ℝ ∞ (actualStationaryEndTimeOffset x L v₀ v₁) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L)))

theorem actualStationary_end_time_offset_matches (x L v₀ v₁ : ℝ) (L₀ : 0<L) :
    (∀ y≤x,actualStationaryEndTimeOffset x L v₀ v₁ y=v₀) ∧
    (∀ y≥x+L,actualStationaryEndTimeOffset x L v₀ v₁ y=v₁) := by
  constructor
  · intro y h
    unfold actualStationaryEndTimeOffset
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) L₀.le),
      mul_zero,add_zero]
  · intro y h
    unfold actualStationaryEndTimeOffset
    have A : 1≤(y-x)/L := (le_div_iff₀ L₀).mpr (by linarith only [h])
    rw [Real.smoothTransition.one_of_one_le A,mul_one]
    ring

theorem actualStationary_end_time_offset_derivative
    (x L v₀ v₁ y : ℝ) (_L₀ : 0<L) :
    HasDerivAt (actualStationaryEndTimeOffset x L v₀ v₁)
      ((v₁-v₀)*(deriv Real.smoothTransition ((y-x)/L)/L)) y := by
  have D : HasDerivAt (fun z : ℝ=>(z-x)/L) (1/L) y :=
    ((hasDerivAt_id y).sub_const x).div_const L
  have S : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have Q := ((S.differentiable (by simp)) ((y-x)/L)).hasDerivAt.comp y D
  have Q' := (Q.const_mul (v₁-v₀)).const_add v₀
  exact Q'.congr_deriv (by ring)

theorem actualStationary_end_time_small_offset_preserves_same_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set (E→L[ℝ]ℝ)) (T R : E→L[ℝ]ℝ) (c K a : ℝ)
    (t₀ : 0<‖T‖) (c₀ : 0<c) (K₀ : 0<K)
    (cap : ball T (c*‖T‖)⊆C) (RN : ‖R‖≤K*‖T‖) (aN : |a|<c/(2*K)) :
    T+a • R∈C := by
  apply cap
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have b : |a| * K<c/2 := by
    have Z := (lt_div_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) K₀)).mp aN
    linarith only [Z]
  have p : |a| * ‖R‖≤(|a| * K)*‖T‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left RN (abs_nonneg a)
  exact p.trans_lt ((mul_lt_mul_of_pos_right b t₀).trans
    (mul_lt_mul_of_pos_right (by linarith only [c₀]) t₀))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_end_time_offset_matches
#print axioms EMClassification.Tod4.actualStationary_end_time_offset_derivative
#print axioms EMClassification.Tod4.actualStationary_end_time_small_offset_preserves_same_cone
