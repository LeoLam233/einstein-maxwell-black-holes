import TOD6_OTHER_END_COMMON_INWARD_TWO_ACTUAL_NORMALS_R4
open Set
namespace EMClassification
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Both active physical inward unit normals have the same pairing f.
A fixed oblique projection direction near the nonzero limiting field
then retains one uniform inward margin at every distant high-f label. -/
theorem other_end_fixed_oblique_projection_margin_from_same_pairing
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (U e : V) (b C a : ℝ) (hb : 0 < b)
    (ν : Set V) (hF : ∀ n ∈ ν, a ≤ h U n)
    (hOp : ∀ w, ∀ n ∈ ν, |h w n| ≤ C*‖w‖)
    (hNear : C*‖e-b • U‖ ≤ b*a/2) :
    ∀ n ∈ ν, b*a/2 ≤ h e n := by
  intro n hn
  have hD := (hOp (e-b • U) n hn).trans hNear
  have hI : h (e-b • U) n = h e n-b*h U n := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hI] at hD
  linarith [(abs_le.mp hD).1,mul_le_mul_of_nonneg_left (hF n hn) hb.le]

end
end EMClassification
#print axioms EMClassification.other_end_fixed_oblique_projection_margin_from_same_pairing