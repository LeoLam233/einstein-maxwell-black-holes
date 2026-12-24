import TOD6_HORIZON_LORENTZ_GRAM_CONTINUOUS_R7

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector already of unit Lorentz length (with either sign)
is fixed by the normalization used in the moving chart. -/
private theorem horizonLorentzNormalize_unit (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : E) (h : |g q q| = 1) : horizonLorentzNormalize g q = q := by
  simp only [horizonLorentzNormalize,h,Real.sqrt_one,inv_one,one_smul]

/-- Simultaneous continuity and reference value through one orthogonal
projection and normalization. The proof does not choose a varying basis. -/
theorem horizon_lorentz_remove_at_seed
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {e v : X → E}
    {x : X} (hG : HorizonFrameJointAt G x) (he : ContinuousAt e x) (hv : ContinuousAt v x)
    (hne : G x (e x) (e x) ≠ 0) (hOrth : G x (e x) (v x) = 0) :
    let w := fun y => horizonLorentzRemove (horizonForgetBilinear (G y)) (e y) (v y)
    ContinuousAt w x ∧ w x = v x := by
  exact ⟨horizonLorentzRemove_continuousAt hG he hv hne,
    horizonLorentzRemove_fix _ hOrth⟩

theorem horizon_lorentz_normalize_at_seed
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {v : X → E}
    {x : X} (hG : HorizonFrameJointAt G x) (hv : ContinuousAt v x)
    (hunit : |G x (v x) (v x)| = 1) :
    let e := fun y => horizonLorentzNormalize (horizonForgetBilinear (G y)) (v y)
    ContinuousAt e x ∧ e x = v x := by
  have hne : G x (v x) (v x) ≠ 0 := by
    intro h
    rw [h,abs_zero] at hunit
    norm_num at hunit
  exact ⟨horizonLorentzNormalize_continuousAt hG hv hne,
    horizonLorentzNormalize_unit _ _ hunit⟩

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_remove_at_seed
#print axioms EMClassification.horizon_lorentz_normalize_at_seed

