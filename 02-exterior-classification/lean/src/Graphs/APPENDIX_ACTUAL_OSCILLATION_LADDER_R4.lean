import TOD4_GRAPH_APPENDIX_ACTUAL_OSCILLATION_PHASE_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Turn the same weak oscillation contraction into a geometric
Hölder ladder, with the affine radius error paid once. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

theorem actualGraph_oscillation_ladder_paid
    (w : ℕ→ℝ) (R β θ : ℝ) (hR : 0≤R) (hβ : 0≤β) (hβθ : β<θ)
    (hStep : ∀ n,w (n+1)≤θ*w n+R*β^n) :
    ∀ n,w n≤θ^n*(w 0+R/(θ-β)) := by
  have hθ : 0≤θ := hβ.trans hβθ.le
  have hδ : 0<θ-β := sub_pos.mpr hβθ
  have hStrong (n : ℕ) : w n≤θ^n*(w 0+R/(θ-β))-R*β^n/(θ-β) := by
    induction n with
    | zero => simp
    | succ n hn =>
      refine (hStep n).trans ((add_le_add (mul_le_mul_of_nonneg_left hn hθ) le_rfl).trans_eq ?_)
      rw [pow_succ,pow_succ]
      field_simp [hδ.ne']
      ring
  intro n
  exact (hStrong n).trans (sub_le_self _ (div_nonneg (mul_nonneg hR (pow_nonneg hβ _)) hδ.le))

theorem actualGraph_geometric_decay_exponent
    {β θ : ℝ} (hβ : 0<β) (hβθ : β<θ) (hθ : θ<1) :
    ∃ α : ℝ,0<α ∧ α<1 ∧ β^α=θ := by
  have hθ₀ : 0<θ := hβ.trans hβθ
  have n₁ : Real.log β < 0 := Real.log_neg hβ (hβθ.trans hθ)
  have n₂ : Real.log θ < 0 := Real.log_neg hθ₀ hθ
  let α := Real.log θ/Real.log β
  refine ⟨α,div_pos_of_neg_of_neg n₂ n₁,?_,?_⟩
  · apply (div_lt_iff_of_neg n₁).2
    rw [one_mul]
    exact Real.log_lt_log hβ hβθ
  · have h : Real.log β*α=Real.log θ := by
      dsimp [α]
      calc
        _ = (Real.log β*(Real.log β)⁻¹)*Real.log θ := by rw [div_eq_mul_inv]; ring
        _ = _ := by rw [mul_inv_cancel₀ n₁.ne,one_mul]
    rw [Real.rpow_def_of_pos hβ,h,Real.exp_log hθ₀]

theorem actualGraph_translate_ladder_to_holder
    {β θ α R d W : ℝ} (hb : 0<β) (ha : 0<α) (hR : 0<R)
    (hW : 0≤W) (hθ : β^α=θ) (n : ℕ) (hd : β^(n+1)*R≤d) :
    W*θ^n≤W*((d/(β*R))^α) := by
  have hd' : β^n≤d/(β*R) := by
    apply (le_div_iff₀ (mul_pos hb hR)).2
    simpa only [pow_succ,mul_assoc] using hd
  have Id (k : ℕ) : θ^k=(β^k)^α := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ,pow_succ,hk,Real.mul_rpow (pow_nonneg hb.le _) hb.le,hθ]
  rw [Id]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hb.le _) hd' ha.le) hW

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_oscillation_ladder_paid
#print axioms EMClassification.Tod4.actualGraph_geometric_decay_exponent
#print axioms EMClassification.Tod4.actualGraph_translate_ladder_to_holder