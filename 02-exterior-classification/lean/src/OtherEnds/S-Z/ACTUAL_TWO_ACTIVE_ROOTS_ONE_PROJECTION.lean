import TOD6_OTHER_END_ACTUAL_ACTIVE_CONSTRAINT_SAME_PROJECTION_ROOT
import TOD6_OTHER_END_ACTUAL_BOTH_ORIGINAL_CONSTRAINTS_OPEN_PROJECTED_SIDE_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Two active constraints use one fixed Cartesian projection, not
independently rotating graph coordinates. Their upper envelope is a
true boundary root of at least one of the same two constraints. -/
theorem other_end_actual_two_active_constraint_upper_root_uses_one_projection
    (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (e x : SpaceModel) (hE : ∀ z, P (E z) = z.1) (he : E (0,1) = e)
    (f g : SpaceModel → ℝ) (hf : f x = 0) (hg : g x = 0)
    (hcf : ContDiffAt ℝ ∞ f x) (hcg : ContDiffAt ℝ ∞ g x)
    (hpf : 0 < fderiv ℝ f x e) (hpg : 0 < fderiv ℝ g x e) :
    ∃ b₁ b₂ : LabelPlane → ℝ,
      b₁ 0 = 0 ∧ b₂ 0 = 0 ∧ ContDiffAt ℝ ∞ b₁ 0 ∧ ContDiffAt ℝ ∞ b₂ 0 ∧
      (∀ y, P (x+E (y,max (b₁ y) (b₂ y))) = P x+y) ∧
      (∀ᶠ y in 𝓝 (0:LabelPlane),
        f (x+E (y,max (b₁ y) (b₂ y))) = 0 ∨ g (x+E (y,max (b₁ y) (b₂ y))) = 0) ∧
      (∀ w, fderiv ℝ b₁ 0 w = -fderiv ℝ f x (E (w,0)) / fderiv ℝ f x e) ∧
      (∀ w, fderiv ℝ b₂ 0 w = -fderiv ℝ g x (E (w,0)) / fderiv ℝ g x e) := by
  obtain ⟨b₁,h₁,hc₁,hz₁,_,hS₁⟩ :=
    other_end_actual_active_constraint_solves_in_same_fixed_projection P E e x hE he f hf hcf hpf
  obtain ⟨b₂,h₂,hc₂,hz₂,_,hS₂⟩ :=
    other_end_actual_active_constraint_solves_in_same_fixed_projection P E e x hE he g hg hcg hpg
  refine ⟨b₁,b₂,h₁,h₂,hc₁,hc₂,fun y => ?_,?_,hS₁,hS₂⟩
  · rw [map_add,hE]
  · filter_upwards [hz₁,hz₂] with y hy₁ hy₂
    rcases le_total (b₁ y) (b₂ y) with h | h
    · exact Or.inr (by simpa only [max_eq_right h] using hy₂)
    · exact Or.inl (by simpa only [max_eq_left h] using hy₁)

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_active_constraint_upper_root_uses_one_projection