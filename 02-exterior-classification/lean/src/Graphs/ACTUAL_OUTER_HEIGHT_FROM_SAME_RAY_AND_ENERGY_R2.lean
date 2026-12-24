import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_KERNEL_R5

/-! Evaluating the very same ray-average estimate at one zero of
the truncation fixes its average. The same genuine truncated
gradient then controls all heights, with no dependence on the
radius of the filling. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

def actualOuterSignedHeightTruncation (B : ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  max (u x-B) 0-max (-u x-B) 0

theorem actualOuter_signed_truncation_recovers_height (B : ℝ) (u : SpaceModel→ℝ)
    (B₀ : 0≤B) (x : SpaceModel) : |u x|≤B+|actualOuterSignedHeightTruncation B u x| := by
  unfold actualOuterSignedHeightTruncation
  by_cases H : u x≤B
  · by_cases N : -u x≤B
    · rw [max_eq_right (sub_nonpos.mpr H),max_eq_right (sub_nonpos.mpr N),sub_self,abs_zero,add_zero]
      exact abs_le.mpr ⟨by linarith only [N],H⟩
    · have N' : 0< -u x-B := sub_pos.mpr (lt_of_not_ge N)
      have G : u x≤0 := by linarith only [N',B₀]
      rw [max_eq_right (sub_nonpos.mpr H),max_eq_left N'.le,zero_sub,abs_neg,
        abs_of_nonneg N'.le,abs_of_nonpos G]
      linarith
  · have H' : 0<u x-B := sub_pos.mpr (lt_of_not_ge H)
    have G : 0≤u x := by linarith only [H',B₀]
    have N : -u x-B≤0 := by linarith only [G,B₀]
    rw [max_eq_left H'.le,max_eq_right N,sub_zero,abs_of_nonneg H'.le,abs_of_nonneg G]
    linarith

theorem actualOuter_height_uniform_from_same_average_and_same_truncated_gradient
    (U : Set SpaceModel) (x₀ : SpaceModel) (X₀ : x₀∈U)
    (u w g : SpaceModel→ℝ) (B K L E m : ℝ)
    (B₀ : 0≤B) (K₀ : 0≤K) (L₀ : 0≤L) (E₀ : 0≤E)
    (H : EqOn w (actualOuterSignedHeightTruncation B u) U)
    (w₀ : w x₀=0) (Lp : MemLp g 2 volume)
    (gL : ∀ y,|g y|≤L) (gE : (∫ y,g y^2)≤E^2)
    (ray : ∀ x∈U,|w x-m| ≤ K*(∫ y,(graphRadialNear ‖y-x‖+graphRadialFar ‖y-x‖)*|g y|)) :
    ∀ x∈U,|u x|≤B+2*K*(L*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*E) := by
  let P := K*(L*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*E)
  have Q (x : SpaceModel) (X : x∈U) : |w x-m|≤P := by
    have S := (Real.sqrt_le_sqrt gE).trans_eq (Real.sqrt_sq E₀)
    have T := actualOuterHeight_kernel_pointwise g Lp L L₀ gL x
    exact (ray x X).trans (mul_le_mul_of_nonneg_left (T.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left S (Real.sqrt_nonneg _)))) K₀)
  have M := Q x₀ X₀
  rw [w₀,zero_sub,abs_neg] at M
  intro x X
  have A := (abs_add_le (w x-m) m).trans (add_le_add (Q x X) M)
  rw [sub_add_cancel] at A
  have R := actualOuter_signed_truncation_recovers_height B u B₀ x
  rw [←H X] at R
  exact R.trans (by dsimp [P] at A ⊢; linarith only [A])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuter_signed_truncation_recovers_height
#print axioms EMClassification.Tod4.actualOuter_height_uniform_from_same_average_and_same_truncated_gradient
