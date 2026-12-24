import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_ANY_FINITE_SEGMENT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COMPATIBLE_ALL_REAL
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_UNIQUE_ON_ORIGINAL_INTERVAL

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {ι E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_frame_segment_exists_backward_every_finite_interval
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    (hLocal : ∀ t : ℝ, ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ →
      a ≤ b → ∀ v : E, ∃ u, HorizonFrameSegment U W A a b u v)
    {a b : ℝ} (hab : a ≤ b) (v : E) :
    ∃ u, HorizonFrameSegment U W A a b u v := by
  let R := fun t => ∃ u, HorizonFrameSegment U W A t b u v
  have hb : R b := by
    obtain ⟨δ,hδ,h⟩ := hLocal b
    exact h b b (mem_ball_self hδ) (mem_ball_self hδ) le_rfl v
  have step (t : ℝ) (ht : t ∈ Iic b) : ∀ᶠ s in 𝓝[Iic b] t, R t ↔ R s := by
    obtain ⟨δ,hδ,h⟩ := hLocal t
    have loc {r s : ℝ} (hs : s ∈ Iic b) (hr' : r ∈ ball t δ) (hs' : s ∈ ball t δ)
        (hrs : r ≤ s) : R r ↔ R s := by
      constructor
      · rintro ⟨u,f,_,hf₀,hf⟩
        exact ⟨f s,f,rfl,hf₀,fun x hx => hf x ⟨hrs.trans hx.1,hx.2⟩⟩
      · rintro ⟨w,hw⟩
        obtain ⟨u,hu⟩ := h r s hr' hs' hrs w
        exact ⟨u,hu.join hrs hs hw⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)] with s hs hs'
    rcases le_total t s with hts|hst
    · exact loc hs (mem_ball_self hδ) hs' hts
    · exact (loc ht hs' (mem_ball_self hδ) hst).symm
  have he := isPreconnected_Iic.induction₂ (fun r s => R r ↔ R s) step
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
    (show b ∈ Iic b from Set.mem_Iic.mpr le_rfl) (show a ∈ Iic b from Set.mem_Iic.mpr hab)
  exact he.mp hb

/-- One original all-real frame from actual local two-way linear
segments and locally injective true ambient chart readings. -/
theorem original_frame_all_real_from_local_both_directions
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F →L[ℝ] F)
    (u : E)
    (hCharts : ∀ t : ℝ, ∃ j, IsOpen (U j) ∧ t ∈ U j ∧ ContinuousOn (A j) (U j) ∧
      ∀ s ∈ U j, Injective (W j s))
    (hLocal : ∀ t : ℝ, ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ → a ≤ b →
      (∀ u : E, ∃ v, HorizonFrameSegment U W (fun j r w => A j r w) a b u v) ∧
      (∀ v : E, ∃ u, HorizonFrameSegment U W (fun j r w => A j r w) a b u v)) :
    ∃ c : ℝ → E, c 0 = u ∧ ∀ t, HorizonFrameAt U W (fun j r w => A j r w) c t := by
  let Q := fun j r w => A j r w
  have hRight (t : ℝ) : ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ → a ≤ b →
      ∀ u : E, ∃ v, HorizonFrameSegment U W Q a b u v := by
    obtain ⟨δ,hδ,h⟩ := hLocal t
    exact ⟨δ,hδ,fun a b ha hb hab => (h a b ha hb hab).1⟩
  have hLeft (t : ℝ) : ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ → a ≤ b →
      ∀ v : E, ∃ u, HorizonFrameSegment U W Q a b u v := by
    obtain ⟨δ,hδ,h⟩ := hLocal t
    exact ⟨δ,hδ,fun a b ha hb hab => (h a b ha hb hab).2⟩
  apply original_frame_from_all_compatible_finite_trajectories U W Q u
  · intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨v,c,_,hc0,hc⟩ := original_frame_segment_exists_backward_every_finite_interval
      U W Q hLeft (neg_nonpos.mpr hn) u
    obtain ⟨w,d,hd0,_,hd⟩ := original_frame_segment_exists_on_every_finite_interval
      U W Q hRight hn u
    let f := fun r => if r ≤ (0:ℝ) then c r else d r
    refine ⟨f,(ite_eq_left le_rfl).trans hc0,?_⟩
    intro t ht
    rcases lt_trichotomy t (0:ℝ) with h|rfl|h
    · apply horizon_frameAt_congr U W Q (hc t ⟨ht.1,h.le⟩)
      filter_upwards [Iio_mem_nhds h] with s hs
      exact ite_eq_left hs.le
    · exact horizon_frameAt_join U W Q (hc 0 ⟨neg_nonpos.mpr hn,le_rfl⟩)
        (hd 0 ⟨le_rfl,hn⟩) (hc0.trans hd0.symm)
    · apply horizon_frameAt_congr U W Q (hd t ⟨h.le,ht.2⟩)
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact ite_eq_right hs.not_ge
  · intro a b ha hb f g h0 hf hg
    exact horizon_frame_unique_on_original_interval U W A hCharts hf hg ⟨ha,hb⟩ h0

end
end EMClassification
#print axioms EMClassification.original_frame_all_real_from_local_both_directions
