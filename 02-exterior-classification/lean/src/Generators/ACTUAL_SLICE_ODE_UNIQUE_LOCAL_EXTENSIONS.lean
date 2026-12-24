import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_COMMON_INTERVAL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- Only locally smooth extensions of the prescribed vector along the
    original slice are needed for uniqueness; off-slice extensions
    need not agree. -/
theorem horizon_actual_slice_ode_unique_with_local_extensions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (S : Set E) {I : Set ℝ} (hIo : IsOpen I) (hI : IsPreconnected I)
    (f g : ℝ → E) (hf : ∀ t ∈ I, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ I, HasDerivAt g (V (g t)) t)
    (hFS : MapsTo f I S) (hGS : MapsTo g I S)
    (hV : ∀ q ∈ S, ∃ U ∈ 𝓝 q, ∃ W : E → E, ContDiffAt ℝ 1 W q ∧ EqOn W V (S ∩ U))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (he₀ : f t₀ = g t₀) :
    EqOn f g I := by
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  let Q : Set I := {t | f t = g t}
  have hfc : Continuous (fun t : I => f t) :=
    continuousOn_iff_continuous_domRestrict.mp (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
  have hgc : Continuous (fun t : I => g t) :=
    continuousOn_iff_continuous_domRestrict.mp (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
  have hQ : IsClosed Q := isClosed_eq hfc hgc
  have hOpen : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro t he
    have hEq : f t = g t := he
    obtain ⟨U,hU,W,hW,hRead⟩ := hV (f t) (hFS t.property)
    obtain ⟨K,J,hJ,hLip⟩ := hW.exists_lipschitzOnWith
    have hUJ : U ∩ J ∈ 𝓝 (f t) := inter_mem hU hJ
    have hUG : U ∩ J ∈ 𝓝 (g t) := by rwa [← hEq]
    have hFe : ∀ᶠ s in 𝓝 (t:ℝ), HasDerivAt f (W (f s)) s ∧ f s ∈ J := by
      filter_upwards [hIo.mem_nhds t.property,(hf t t.property).continuousAt.tendsto hUJ] with s hs hs'
      exact ⟨(hf s hs).congr_deriv (hRead ⟨hFS hs,hs'.1⟩).symm,hs'.2⟩
    have hGe : ∀ᶠ s in 𝓝 (t:ℝ), HasDerivAt g (W (g s)) s ∧ g s ∈ J := by
      filter_upwards [hIo.mem_nhds t.property,(hg t t.property).continuousAt.tendsto hUG] with s hs hs'
      exact ⟨(hg s hs).congr_deriv (hRead ⟨hGS hs,hs'.1⟩).symm,hs'.2⟩
    have hEq' := ODE_solution_unique_of_eventually (v:=fun _ => W) (s:=fun _ => J)
      (Eventually.of_forall fun _ => hLip) hFe hGe hEq
    exact continuous_subtype_val.continuousAt.tendsto.eventually hEq'
  have hall : Q = univ := (show IsClopen Q from ⟨hQ,hOpen⟩).eq_univ ⟨⟨t₀,ht₀⟩,he₀⟩
  intro t ht
  have h : (⟨t,ht⟩ : I) ∈ Q := by rw [hall]; trivial
  exact h

end EMClassification
#print axioms EMClassification.horizon_actual_slice_ode_unique_with_local_extensions