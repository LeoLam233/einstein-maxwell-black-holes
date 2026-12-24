import TOD6_HORIZON_GENERATOR_SLICE_ODE_PASTE_TERMINAL_R3
import TOD6_HORIZON_GENERATOR_COMPACT_ORBIT_FINITE_LIMIT_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A slice orbit confined in one fixed compact buffer reaches an
    actual point of that buffer and restarts there. The local restart
    is required to lie in the same lifted physical slice. -/
theorem horizon_generator_actual_slice_ode_continue_at_finite_terminal_on_compact_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a a' b : ℝ} (haa : a ≤ a') (hab : a' < b) (K S : Set E) (hK : IsCompact K) (_hKS : K ⊆ S)
    (V : E → E) (hV : ContinuousOn V K)
    (f : ℝ → E) (hIn : MapsTo f (Ioo a' b) K) (hInS : MapsTo f (Ioo a b) S)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t)
    (hLocal : ∀ q ∈ K, ∃ δ > (0:ℝ), ∃ g : ℝ → E,
      g b = q ∧ MapsTo g (Icc b (b+δ)) S ∧
      ∀ t ∈ Ico b (b+δ), HasDerivAt g (V (g t)) t) :
    ∃ c > b, ∃ F : ℝ → E, EqOn F f (Ioo a b) ∧ MapsTo F (Ioo a c) S ∧
      ∀ t ∈ Ioo a c, HasDerivAt F (V (F t)) t := by
  have hSub : Ioo a' b ⊆ Ioo a b := Ioo_subset_Ioo haa le_rfl
  obtain ⟨q,hq,hlim⟩ := horizon_generator_compact_integral_curve_has_finite_limit
    K hK V hV f hab hIn (fun t ht => hd t (hSub ht))
  obtain ⟨δ,hδ,g,hg,hgS,hgD⟩ := hLocal q hq
  let A := Function.update f b q
  have hA₀ : A b = q := by simp [A]
  have hAe : EqOn A f (Ioo a b) := fun t ht => by simp [A,ht.2.ne]
  have hAev : A =ᶠ[𝓝[Ioo a' b] b] f :=
    mem_of_superset (self_mem_nhdsWithin : Ioo a' b ∈ 𝓝[Ioo a' b] b) (fun t ht => hAe (hSub ht))
  have hAlim : Tendsto A (𝓝[Ioo a' b] b) (𝓝 (A b)) := by
    rw [hA₀]
    exact hlim.congr' hAev.symm
  have hAD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (V (f t)) t := by
    apply (hd t ht).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    simp [A,(show s < b from hs).ne]
  have hInside : Tendsto f (𝓝[Ioo a' b] b) (𝓝[K] q) := by
    change Tendsto f (𝓝[Ioo a' b] b) (𝓝 q ⊓ 𝓟 K)
    simpa only [inf_idem] using hlim.inf (tendsto_principal.mpr
      (mem_of_superset (self_mem_nhdsWithin : Ioo a' b ∈ 𝓝[Ioo a' b] b) hIn))
  have hLeft := horizon_slice_ode_terminal_left_derivative A (V ∘ f) hab (V q) hAlim
    ((hV q hq).tendsto.comp hInside) (fun t ht => hAD t (hSub ht))
  let F := fun t => if t < b then A t else g t
  have hF₀ : F b = q := by simp [F,hg]
  refine ⟨b+δ, by linarith, F, ?_, ?_, ?_⟩
  · intro t ht
    rw [show F t = A t from by simp [F,ht.2],hAe ht]
  · intro t ht
    by_cases h : t < b
    · rw [show F t = A t from by simp [F,h],hAe ⟨ht.1,h⟩]
      exact hInS ⟨ht.1,h⟩
    · rw [show F t = g t from by simp [F,h]]
      exact hgS ⟨le_of_not_gt h, ht.2.le⟩
  · intro t ht
    rcases lt_trichotomy t b with h|he|h
    · have ht' : t ∈ Ioo a b := ⟨ht.1,h⟩
      rw [show F t = A t from by simp [F,h],hAe ht']
      apply (hAD t ht').congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [F,(show s < b from hs)]
    · subst t
      rw [hF₀]
      apply horizon_slice_ode_paste_at_terminal A g hab (V q) (hA₀.trans hg.symm) hLeft
      simpa only [hg] using hgD b ⟨le_rfl,ht.2⟩
    · rw [show F t = g t from by simp [F,not_lt_of_ge h.le]]
      apply (hgD t ⟨h.le,ht.2⟩).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [F,not_lt_of_ge (le_of_lt (show b < s from hs))]

end EMClassification
#print axioms EMClassification.horizon_generator_actual_slice_ode_continue_at_finite_terminal_on_compact_tail