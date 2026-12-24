import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- Along a connected open time interval, actual lifted ODE segments
    through one original point agree. Only local smoothness along the
    common physical slice is used, not a global Lipschitz constant. -/
theorem horizon_actual_slice_ode_unique_on_common_open_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) {I : Set ℝ} (hIo : IsOpen I) (hI : IsPreconnected I)
    (f g : ℝ → E) (hf : ∀ t ∈ I, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ I, HasDerivAt g (V (g t)) t)
    (hV : ∀ t ∈ I, ContDiffAt ℝ 1 V (f t))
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
    obtain ⟨K,U,hU,hLip⟩ := (hV t t.property).exists_lipschitzOnWith
    have hUg : U ∈ 𝓝 (g t) := by rwa [← hEq]
    have hFe : ∀ᶠ s in 𝓝 (t:ℝ), HasDerivAt f (V (f s)) s ∧ f s ∈ U := by
      filter_upwards [hIo.mem_nhds t.property,(hf t t.property).continuousAt.tendsto hU] with s hs hs'
      exact ⟨hf s hs,hs'⟩
    have hGe : ∀ᶠ s in 𝓝 (t:ℝ), HasDerivAt g (V (g s)) s ∧ g s ∈ U := by
      filter_upwards [hIo.mem_nhds t.property,(hg t t.property).continuousAt.tendsto hUg] with s hs hs'
      exact ⟨hg s hs,hs'⟩
    have hEq' := ODE_solution_unique_of_eventually (v:=fun _ => V) (s:=fun _ => U)
      (Eventually.of_forall fun _ => hLip) hFe hGe hEq
    exact continuous_subtype_val.continuousAt.tendsto.eventually hEq'
  have hall : Q = univ := (show IsClopen Q from ⟨hQ,hOpen⟩).eq_univ ⟨⟨t₀,ht₀⟩,he₀⟩
  intro t ht
  have h : (⟨t,ht⟩ : I) ∈ Q := by rw [hall]; trivial
  exact h

end EMClassification
#print axioms EMClassification.horizon_actual_slice_ode_unique_on_common_open_interval