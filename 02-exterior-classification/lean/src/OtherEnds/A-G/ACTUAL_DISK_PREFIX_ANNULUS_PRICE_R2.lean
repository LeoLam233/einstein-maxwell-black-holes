import TOD6_OTHER_END_ACTUAL_SPATIAL_AND_ORIGINAL_LABEL_LIMIT_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

/-- A projected radius of duration ≤1 cannot move its original Cartesian
label by more than the uniform inverse-slope budget. The required compact
annulus is centered at the ORIGINAL escaping center, not at the projection. -/
theorem other_end_actual_disk_prefix_remains_in_closed_cartesian_annulus
    (G : ℝ → E) (x : E) (b L : ℝ) (hb : b ≤ 1) (hL : 0 ≤ L) (hStart : G 0 = x)
    (hSpeed : ∀ s ∈ Ico 0 b, ∀ t ∈ Ico 0 b, dist (G s) (G t) ≤ L * dist s t) :
    ∀ t ∈ Ico 0 b, ‖x‖-L ≤ ‖G t‖ ∧ ‖G t‖ ≤ ‖x‖+L := by
  intro t ht
  have h0 : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hp := hSpeed t ht 0 h0
  rw [hStart,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hp
  have hprice : dist (G t) x ≤ L := hp.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.le.trans hb) hL)
  rw [dist_eq_norm] at hprice
  have h := (abs_norm_sub_norm_le (G t) x).trans hprice
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_disk_prefix_remains_in_closed_cartesian_annulus

