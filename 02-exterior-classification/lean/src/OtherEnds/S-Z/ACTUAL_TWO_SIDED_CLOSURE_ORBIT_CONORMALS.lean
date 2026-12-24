import TOD6_OTHER_END_ACTUAL_ORIGINAL_BOUNDARY_WEAK_SIGNED_CONSTRAINTS_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- At a real two-constraint corner, a differentiable two-sided orbit in
the closed selected side annihilates both true conormals. This only needs
local preservation of the selected closure, not any smooth continuation
of the original hypersurfaces on their inactive sides. -/
theorem other_end_actual_two_sided_closure_orbit_annihilates_both_constraints
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D U : Set X) (hU : IsOpen U) (f g : X → ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hSign : ∀ z ∈ U, z ∈ D ↔ 0 < f z ∧ 0 < g z)
    (c : ℝ → X) (t : ℝ) (v : X)
    (hc : HasDerivAt c v t) (hNear : ∀ᶠ s in 𝓝 t, c s ∈ U ∧ c s ∈ closure D)
    (hF : DifferentiableAt ℝ f (c t)) (hG : DifferentiableAt ℝ g (c t))
    (h₀ : f (c t) = 0) (h₁ : g (c t) = 0) :
    fderiv ℝ f (c t) v = 0 ∧ fderiv ℝ g (c t) v = 0 := by
  have hP : ∀ᶠ s in 𝓝 t, 0 ≤ f (c s) ∧ 0 ≤ g (c s) := by
    filter_upwards [hNear] with s hs
    by_cases hout : c s ∈ D
    · obtain ⟨h0,h1⟩ := (hSign (c s) hs.1).mp hout
      exact ⟨h0.le,h1.le⟩
    · obtain ⟨h0,h1,_⟩ := other_end_actual_original_signed_boundary_reads_weak_constraints
        D U hU f g hf hg hSign hs.1 hs.2 hout
      exact ⟨h0,h1⟩
  have hMinF : IsLocalMin (f ∘ c) t := hP.mono (fun s hs => by change f (c t) ≤ f (c s); simpa only [h₀] using hs.1)
  have hMinG : IsLocalMin (g ∘ c) t := hP.mono (fun s hs => by change g (c t) ≤ g (c s); simpa only [h₁] using hs.2)
  exact ⟨hMinF.hasDerivAt_eq_zero (hF.hasFDerivAt.comp_hasDerivAt t hc),
    hMinG.hasDerivAt_eq_zero (hG.hasFDerivAt.comp_hasDerivAt t hc)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_sided_closure_orbit_annihilates_both_constraints