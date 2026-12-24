import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_SLICE_ODE_SAME_SLICE

open Set Function
namespace EMClassification

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Restart the autonomous on-slice field at the terminal physical
    point and at the precise old curve's terminal parameter. -/
theorem horizon_actual_affine_slice_ode_at_requested_time
    (A : Set ((ℝ × B) × ℝ)) (e : B)
    (V : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ))
    (hV : ∀ p ∈ A, ∀ R : HorizonActualSliceHeightGerm A p,
      V p = horizonGraphHeightVector e R.h p)
    {p : (ℝ × B) × ℝ} (hp : p ∈ A) (R : HorizonActualSliceHeightGerm A p)
    (b : ℝ) :
    ∃ δ > (0:ℝ), ∃ f : ℝ → (ℝ × B) × ℝ, f b = p ∧
      MapsTo f (Icc b (b+δ)) A ∧
      ∀ t ∈ Ico b (b+δ), HasDerivAt f (V (f t)) t := by
  obtain ⟨ε,hε,g,hg,hIn,hD⟩ := horizon_actual_affine_slice_ode_exists_in_same_slice A e V hV hp R
  let τ := fun t => (t-b)+p.1.1
  let f := g ∘ τ
  have hτ₀ : τ b = p.1.1 := by simp [τ]
  have hτ (t : ℝ) (ht : t ∈ Icc b (b+ε/2)) :
      τ t ∈ Ioo (p.1.1-ε) (p.1.1+ε) := by
    change p.1.1-ε < τ t ∧ τ t < p.1.1+ε
    dsimp only [τ]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨ε/2,half_pos hε,f,?_ ,?_,?_⟩
  · exact (congrArg g hτ₀).trans hg
  · exact fun t ht => hIn (hτ t ht)
  · intro t ht
    have hd : HasDerivAt τ 1 t := ((hasDerivAt_id' t).sub_const b).add_const p.1.1
    have h := (hD (τ t) (hτ t ⟨ht.1,ht.2.le⟩)).hasFDerivAt.comp_hasDerivAt t hd
    apply h.congr_deriv
    change (1:ℝ) • V (g (τ t)) = V (g (τ t))
    exact one_smul ℝ _

end EMClassification
#print axioms EMClassification.horizon_actual_affine_slice_ode_at_requested_time