import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_SEGMENT_JOIN_R2

open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {ι E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem HorizonFrameSegment.restrict_right
    {U : ι → Set ℝ} {W : ι → ℝ → E → F} {A : ι → ℝ → F → F}
    {a b c : ℝ} (hbc : b ≤ c) {u v : E}
    (h : HorizonFrameSegment U W A a c u v) :
    ∃ w, HorizonFrameSegment U W A a b u w := by
  obtain ⟨f,ha,_,hf⟩ := h
  exact ⟨f b, f,ha,rfl,fun _ ht => hf _ ⟨ht.1,ht.2.trans hbc⟩⟩

/-- Any finite length of actual frame trajectory is produced by
local chart segments. The proof never chooses a global coordinate
chart on the original orbit. -/
theorem original_frame_segment_exists_on_every_finite_interval
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    (hLocal : ∀ t : ℝ, ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ →
      a ≤ b → ∀ u : E, ∃ v, HorizonFrameSegment U W A a b u v)
    {a b : ℝ} (hab : a ≤ b) (u : E) :
    ∃ v, HorizonFrameSegment U W A a b u v := by
  let R := fun t => ∃ v, HorizonFrameSegment U W A a t u v
  have ha : R a := by
    obtain ⟨δ,hδ,h⟩ := hLocal a
    exact h a a (mem_ball_self hδ) (mem_ball_self hδ) le_rfl u
  have step (t : ℝ) (ht : t ∈ Ici a) : ∀ᶠ s in 𝓝[Ici a] t, R t ↔ R s := by
    obtain ⟨δ,hδ,h⟩ := hLocal t
    have loc {r s : ℝ} (hr : r ∈ Ici a) (hr' : r ∈ ball t δ) (hs' : s ∈ ball t δ)
        (hrs : r ≤ s) : R r ↔ R s := by
      constructor
      · rintro ⟨v,hv⟩
        obtain ⟨w,hw⟩ := h r s hr' hs' hrs v
        exact ⟨w,hv.join hr hrs hw⟩
      · rintro ⟨w,hw⟩
        exact hw.restrict_right hrs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)] with s hs hs'
    rcases le_total t s with hts|hst
    · exact loc ht (mem_ball_self hδ) hs' hts
    · exact (loc hs hs' (mem_ball_self hδ) hst).symm
  have he := isPreconnected_Ici.induction₂ (fun r s => R r ↔ R s) step
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
    (show a ∈ Ici a from Set.mem_Ici.mpr le_rfl) (show b ∈ Ici a from Set.mem_Ici.mpr hab)
  exact he.mp ha

end
end EMClassification
#print axioms EMClassification.original_frame_segment_exists_on_every_finite_interval
