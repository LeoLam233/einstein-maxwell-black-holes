import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_AUTONOMOUS_FIELD_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Real linear frame evolution on any nonempty compact interval,
with no small-time restriction and no rescaling of the frame vector. -/
theorem horizon_generator_linear_frame_on_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (v : E) :
    ∃ u : ℝ → E, u a = v ∧ ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t := by
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  let F := fun s : ℝ => a + D*s
  let R := fun t : ℝ => (t-a)/D
  have hF (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : F s ∈ Icc a b := by
    have hh := mul_le_mul_of_nonneg_left hs.2 hD.le
    rw [mul_one] at hh
    exact ⟨by dsimp [F]; linarith [mul_nonneg hD.le hs.1],by dsimp [F,D] at *; linarith⟩
  have hR (t : ℝ) (ht : t ∈ Icc a b) : R t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hD.le,
      (div_le_iff₀ hD).mpr (by rw [one_mul]; exact sub_le_sub_right ht.2 _)⟩
  have hRF (t : ℝ) : F (R t) = t := by
    dsimp [F,R]
    rw [mul_div_cancel₀ _ hD.ne']
    ring
  let B := fun s => D • A (F s)
  have hFc : Continuous F := continuous_const.add (continuous_const.mul continuous_id)
  have hBc : ContinuousOn B (Icc (0:ℝ) 1) := by
    exact (continuousOn_const (c := D)).smul (hA.comp hFc.continuousOn hF)
  obtain ⟨w,hw0,hw⟩ := actual_linear_transport_exists hBc v
  refine ⟨w ∘ R,?_,?_⟩
  · simpa only [Function.comp_apply,R,sub_self,zero_div] using hw0
  intro t ht
  have hdR : HasDerivAt R D⁻¹ t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const a).div_const D
  have he := (hw (R t) (hR t ht)).scomp t hdR
  change HasDerivAt (w ∘ R) (D⁻¹ • (B (R t) (w (R t)))) t at he
  simpa only [B,hRF,smul_apply,inv_smul_smul₀ hD.ne',Function.comp_apply] using he

end
end EMClassification
#print axioms EMClassification.horizon_generator_linear_frame_on_interval
