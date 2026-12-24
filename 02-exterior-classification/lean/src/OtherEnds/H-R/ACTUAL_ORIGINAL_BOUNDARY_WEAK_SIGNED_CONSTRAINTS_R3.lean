import TOD6_OTHER_END_ACTUAL_TWO_SIGNED_ROOTS_ONE_ROOM_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- Boundary of the *actual selected open side* in a signed room lies on
the nonnegative constraints, with at least one equality. No assumption
about differentiability of the maximum envelope is used. -/
theorem other_end_actual_original_signed_boundary_reads_weak_constraints
    (D U : Set X) (hU : IsOpen U) (f g : X → ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hSign : ∀ z ∈ U, z ∈ D ↔ 0 < f z ∧ 0 < g z)
    {q : X} (hq : q ∈ U) (hCl : q ∈ closure D) (hOut : q ∉ D) :
    0 ≤ f q ∧ 0 ≤ g q ∧ (f q = 0 ∨ g q = 0) := by
  have _ : NeBot (𝓝[D] q) := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hNearU : ∀ᶠ z in 𝓝[D] q, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hq)
  have hNear : ∀ᶠ z in 𝓝[D] q, z ∈ U ∧ z ∈ D := hNearU.and self_mem_nhdsWithin
  have hSub : 𝓝[D] q ≤ 𝓝[U] q := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono (fun _ hz => hz.1)))
  have hF : 0 ≤ f q := isClosed_Ici.mem_of_tendsto
    ((hf q hq).mono_left hSub) (hNear.mono (fun z hz => ((hSign z hz.1).mp hz.2).1.le))
  have hG : 0 ≤ g q := isClosed_Ici.mem_of_tendsto
    ((hg q hq).mono_left hSub) (hNear.mono (fun z hz => ((hSign z hz.1).mp hz.2).2.le))
  refine ⟨hF,hG,?_⟩
  by_contra! h
  exact hOut ((hSign q hq).mpr ⟨lt_of_le_of_ne hF h.1.symm,lt_of_le_of_ne hG h.2.symm⟩)

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_signed_boundary_reads_weak_constraints
