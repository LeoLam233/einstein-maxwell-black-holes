import RAY_ACTUAL_FLIGHT_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {ι E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All available chart readings of a vector along the same already
fixed original base curve satisfy their written frame equation. -/
def HorizonFrameAt (U : ι → Set ℝ) (W : ι → ℝ → E → F)
    (A : ι → ℝ → F → F) (c : ℝ → E) (t : ℝ) : Prop :=
  ∀ j, t ∈ U j → HasDerivAt (fun s => W j s (c s)) (A j t (W j t (c t))) t

/-- Match the original vector at a joint. The left/right true
derivatives then join in every chart containing that event. -/
theorem horizon_frameAt_join
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    {c d : ℝ → E} {t : ℝ} (hc : HorizonFrameAt U W A c t)
    (hd : HorizonFrameAt U W A d t) (he : c t = d t) :
    HorizonFrameAt U W A (fun s => if s ≤ t then c s else d s) t := by
  let f := fun s => if s ≤ t then c s else d s
  have h₀ : f t = c t := ite_eq_left le_rfl
  have hL : EqOn f c (Iic t) := fun _ h => ite_eq_left h
  have hR : EqOn f d (Ici t) := by
    intro s hs
    change t ≤ s at hs
    rcases eq_or_lt_of_le hs with rfl|hs'
    · exact h₀.trans he
    · exact ite_eq_right (not_le.mpr hs')
  intro j hj
  change HasDerivAt (fun s => W j s (f s)) (A j t (W j t (f t))) t
  rw [h₀]
  have hl := (hc j hj).hasDerivWithinAt.congr (s:=Iic t)
    (f₁:=fun s => W j s (f s))
    (fun s hs => congrArg (W j s) (hL hs)) (congrArg (W j t) h₀)
  have hr₀ := (hd j hj).hasDerivWithinAt (s:=Ici t)
  have hr₁ : HasDerivWithinAt (fun s => W j s (d s)) (A j t (W j t (c t))) (Ici t) t := by
    rw [he]
    exact hr₀
  have hr := hr₁.congr (s:=Ici t)
    (f₁:=fun s => W j s (f s))
    (fun s hs => congrArg (W j s) (hR hs)) (congrArg (W j t) (h₀.trans he))
  have ha := hl.union hr
  rwa [Iic_union_Ici,hasDerivWithinAt_univ] at ha

theorem horizon_frameAt_congr
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    {c d : ℝ → E} {t : ℝ} (hc : HorizonFrameAt U W A c t)
    (he : d =ᶠ[𝓝 t] c) : HorizonFrameAt U W A d t := by
  intro j hj
  rw [he.eq_of_nhds]
  exact (hc j hj).congr_of_eventuallyEq (he.mono (fun s hs => congrArg (W j s) hs))

def HorizonFrameSegment (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    (a b : ℝ) (u v : E) : Prop :=
  ∃ c : ℝ → E, c a = u ∧ c b = v ∧ ∀ t ∈ Icc a b, HorizonFrameAt U W A c t

theorem HorizonFrameSegment.join
    {U : ι → Set ℝ} {W : ι → ℝ → E → F} {A : ι → ℝ → F → F}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {u v w : E}
    (h₁ : HorizonFrameSegment U W A a b u v) (h₂ : HorizonFrameSegment U W A b c v w) :
    HorizonFrameSegment U W A a c u w := by
  obtain ⟨f,hfa,hfb,hf⟩ := h₁
  obtain ⟨g,hgb,hgc,hg⟩ := h₂
  let h := fun t => if t ≤ b then f t else g t
  have he : f b = g b := hfb.trans hgb.symm
  refine ⟨h,(ite_eq_left hab).trans hfa,?_,?_⟩
  · by_cases hc : c = b
    · subst c
      exact (ite_eq_left le_rfl).trans (he.trans hgc)
    · exact (ite_eq_right (lt_of_le_of_ne hbc (Ne.symm hc)).not_ge).trans hgc
  intro t ht
  rcases lt_trichotomy t b with hLt|hEq|hGt
  · apply horizon_frameAt_congr U W A (hf t ⟨ht.1,hLt.le⟩)
    filter_upwards [Iio_mem_nhds hLt] with s hs
    exact ite_eq_left hs.le
  · subst t
    exact horizon_frameAt_join U W A (hf b ⟨hab,le_rfl⟩) (hg b ⟨le_rfl,hbc⟩) he
  · apply horizon_frameAt_congr U W A (hg t ⟨hGt.le,ht.2⟩)
    filter_upwards [Ioi_mem_nhds hGt] with s hs
    exact ite_eq_right hs.not_ge

end
end EMClassification
#print axioms EMClassification.horizon_frameAt_join
#print axioms EMClassification.HorizonFrameSegment.join
