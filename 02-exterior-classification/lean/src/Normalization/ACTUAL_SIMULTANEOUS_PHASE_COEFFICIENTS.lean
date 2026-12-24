import TOD2_NORM_ACTUAL_SMOOTH_PHASE_COEFFICIENT_TAME_R2

/-! The finite coefficient families needed by one actual
phase use one compact-cluster constant, not pointwise
choices changing with height, derivative direction or row. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2550000

theorem norm_actual_smooth_phase_family_uniform_bounds
    {V I:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
    (K:Set V) (p₀:V) (base:p₀∈K) (hk:IsCompact K) (conv:Convex ℝ K)
    (a:I→V→ℝ) (reg:∀i p,p∈K→ContDiffAt ℝ 1 (a i) p) :
    ∃C>0,
      (∀i p,p∈K→|a i p-a i p₀|≤C*‖p-p₀‖ ∧ |a i p|≤C) ∧
      ∀{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u:E→V) (x v:E),DifferentiableAt ℝ u x→u x∈K→
        ∀i,|fderiv ℝ (a i ∘ u) x v|≤C*‖fderiv ℝ u x v‖ := by
  classical
  have H (i:I) := norm_actual_smooth_phase_coefficient_uniform_bounds K p₀ base hk conv (a i) (reg i)
  choose C cp ba bd using H
  let U := 1+∑i,C i
  have U0 : 0<U := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _=>(cp j).le))
  have Uc (i:I) : C i≤U := (Finset.single_le_sum (fun j _=>(cp j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1))
  refine ⟨U,U0,fun i p hp=>⟨(ba i p hp).1.trans (mul_le_mul_of_nonneg_right (Uc i) (norm_nonneg _)),
    (ba i p hp).2.trans (Uc i)⟩,?_⟩
  intro E _ _ u x v du hu i
  exact (bd i u x v du hu).trans (mul_le_mul_of_nonneg_right (Uc i) (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_smooth_phase_family_uniform_bounds
