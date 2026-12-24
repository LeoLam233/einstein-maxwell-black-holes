import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_INTERVAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Solve the same real linear frame evolution from the right
endpoint. No bound on the unknown vector is required to cross a
compact chart segment in either direction. -/
theorem horizon_generator_linear_frame_on_interval_from_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (v : E) :
    ∃ u : ℝ → E, u b = v ∧ ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t := by
  let R := fun t : ℝ => a+b-t
  let B := fun t : ℝ => -A (R t)
  have hR : MapsTo R (Icc a b) (Icc a b) := by
    intro t ht
    exact ⟨by dsimp only [R]; linarith [ht.2],by dsimp only [R]; linarith [ht.1]⟩
  have hRc : Continuous R := continuous_const.sub continuous_id
  have hR' (t : ℝ) : HasDerivAt R (-1) t := (hasDerivAt_id t).const_sub (a+b)
  have hBc : ContinuousOn B (Icc a b) := (hA.comp hRc.continuousOn hR).neg
  obtain ⟨w,hw0,hw⟩ := horizon_generator_linear_frame_on_interval a b hab B hBc v
  refine ⟨w ∘ R,?_,?_⟩
  · change w (a+b-b) = v
    rwa [add_sub_cancel_right]
  intro t ht
  have he := (hw (R t) (hR ht)).scomp t (hR' t)
  have hRR : R (R t) = t := by dsimp only [R]; ring
  change HasDerivAt (w ∘ R) ((-1:ℝ) • ((-A (R (R t))) (w (R t)))) t at he
  simpa only [hRR,neg_apply,neg_smul,one_smul,neg_neg,Function.comp_apply] using he

end
end EMClassification
#print axioms EMClassification.horizon_generator_linear_frame_on_interval_from_right
