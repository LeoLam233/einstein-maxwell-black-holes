import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_COMPACT_NATIVE_METRIC_FAMILY_ORIENTS_ITS_UNIT_CONE_WITH_THE_LITERAL_VERTICAL_R2
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Checking every pair after normalization pays the actual
bundled bilinear norm. This does not use continuity of a
higher nested operator norm on a varying family. -/
theorem actualS1_real_bilinear_operator_norm_le_of_unit_pair_absolute_price
    (B : E→L[ℝ]E→L[ℝ]ℝ) (C : ℝ) (C₀ : 0≤C)
    (test : ∀ v w : E,‖v‖=1→‖w‖=1→|B v w|≤C) :
    ‖B‖≤C := by
  apply B.opNorm_le_bound C₀
  intro v
  apply (B v).opNorm_le_bound (mul_nonneg C₀ (norm_nonneg _))
  intro w
  by_cases V : v=0
  · simp [V]
  by_cases W : w=0
  · simp [W]
  have vp := norm_pos_iff.mpr V
  have wp := norm_pos_iff.mpr W
  let v' := ‖v‖⁻¹•v
  let w' := ‖w‖⁻¹•w
  have v1 : ‖v'‖=1 := by
    dsimp [v']
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr vp.le),inv_mul_cancel₀ vp.ne']
  have w1 : ‖w'‖=1 := by
    dsimp [w']
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr wp.le),inv_mul_cancel₀ wp.ne']
  have q := test v' w' v1 w1
  have vR : v=‖v‖•v' := by
    rw [show ‖v‖•v'=‖v‖•(‖v‖⁻¹•v) from rfl,smul_smul,mul_inv_cancel₀ vp.ne',one_smul]
  have wR : w=‖w‖•w' := by
    rw [show ‖w‖•w'=‖w‖•(‖w‖⁻¹•w) from rfl,smul_smul,mul_inv_cancel₀ wp.ne',one_smul]
  have eq : B v w=‖v‖*(‖w‖*B v' w') := by
    conv_lhs => rw [vR,wR]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  rw [Real.norm_eq_abs,eq,abs_mul,abs_mul,abs_of_nonneg vp.le,abs_of_nonneg wp.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q wp.le) vp.le).trans_eq (by ring)

set_option maxHeartbeats 4200000 in
/-- A compact family of genuine (real, finite-dimensional)
bilinear forms has a uniform full operator norm, proved
directly by evaluating the two unit spheres. The same
argument works for any true native Lorentz matrix. -/
theorem actualS1_compact_true_unit_pair_tests_pay_uniform_original_bilinear_operator_norm
    {X : Type*} [TopologicalSpace X] [FiniteDimensional ℝ E]
    (K : Set X) (KC : IsCompact K) (g : X→E→L[ℝ]E→L[ℝ]ℝ)
    (gc : ContinuousOn g K) :
    ∃ C≥0,∀ x∈K,‖g x‖≤C := by
  let S := sphere (0:E) 1
  let Q := K×ˢ(S×ˢS)
  have Qc : IsCompact Q := KC.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  let f (p : X×E×E) : ℝ := g p.1 p.2.1 p.2.2
  have fc : ContinuousOn f Q :=
    ((gc.comp continuous_fst.continuousOn (fun _ X=>X.1)).clm_apply
      (continuous_fst.comp continuous_snd).continuousOn).clm_apply
        (continuous_snd.comp continuous_snd).continuousOn
  obtain ⟨C,M⟩ := Qc.bddAbove_image fc.abs
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x X
  apply actualS1_real_bilinear_operator_norm_le_of_unit_pair_absolute_price (g x) _ (le_max_right _ _)
  intro v w V W
  have vs : v∈S := by simpa only [S,mem_sphere,dist_zero_right] using V
  have ws : w∈S := by simpa only [S,mem_sphere,dist_zero_right] using W
  have a : |f (x,v,w)|≤C := M ⟨(x,v,w),⟨X,vs,ws⟩,rfl⟩
  exact a.trans (le_max_left _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_real_bilinear_operator_norm_le_of_unit_pair_absolute_price
#print axioms EMClassification.Tod4.actualS1_compact_true_unit_pair_tests_pay_uniform_original_bilinear_operator_norm
