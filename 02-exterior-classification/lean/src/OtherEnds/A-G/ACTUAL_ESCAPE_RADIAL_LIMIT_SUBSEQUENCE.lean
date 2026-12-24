import TOD6_OTHER_END_NORMALIZED_ESCAPE_SAME_PROJECTION_R2
import NULL_AREA_RESTRICTED_LABEL_JET_R3
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Escaping points of the SAME original marked tail have a subsequence
with a definite limiting Euclidean radial direction. -/
theorem other_end_actual_escaping_labels_have_radial_limit_subsequence
    (x : ℕ → SpaceModel) (hx : ∀ n, x n ≠ 0)
    (hEsc : Tendsto (fun n => ‖x n‖) atTop atTop) :
    ∃ d : SpaceModel, ‖d‖ = 1 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => ‖x (σ n)‖) atTop atTop ∧
      Tendsto (fun n => ‖x (σ n)‖⁻¹ • x (σ n)) atTop (𝓝 d) := by
  let y := fun n => ‖x n‖⁻¹ • x n
  have hY (n : ℕ) : y n ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right]
    change ‖‖x n‖⁻¹ • x n‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hx n))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx n))]
  obtain ⟨d,hd,σ,hσ,hLimit⟩ := (isCompact_sphere (0:SpaceModel) 1).isSeqCompact (x:=y) hY
  exact ⟨d,by simpa [mem_sphere,dist_zero_right] using hd,σ,hσ,
    hEsc.comp hσ.tendsto_atTop,hLimit⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_escaping_labels_have_radial_limit_subsequence

