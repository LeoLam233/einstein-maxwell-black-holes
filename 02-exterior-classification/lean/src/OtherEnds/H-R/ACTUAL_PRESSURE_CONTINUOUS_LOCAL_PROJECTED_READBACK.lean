import TOD6_OTHER_END_ACTUAL_SAME_PRESSURE_CONTINUITY_ROOT_SWITCH_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Local pressure readback through the true projection proves continuity
on the original carrier; the projection may vary independently from
room to room for this purpose. -/
theorem other_end_actual_pressure_continuous_from_same_local_projected_readback
    {X : Type*} [TopologicalSpace X] (K : Set X) (p : X → ℝ)
    (hRoom : ∀ q ∈ K, ∃ U ∈ 𝓝 q, ∃ π : X → LabelPlane, ∃ f : LabelPlane → ℝ,
      ContinuousWithinAt π K q ∧ ContinuousAt f (π q) ∧
      ∀ l ∈ U ∩ K, p l = f (π l)) :
    ContinuousOn p K := by
  intro q hq
  obtain ⟨U,hU,π,f,hπ,hF,hE⟩ := hRoom q hq
  have hEq : p =ᶠ[𝓝[K] q] f ∘ π := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with l hl hk
    exact hE l ⟨hl,hk⟩
  have hVal := hE q ⟨mem_of_mem_nhds hU,hq⟩
  change Tendsto p (𝓝[K] q) (𝓝 (p q))
  rw [hVal]
  exact (hF.tendsto.comp hπ).congr' hEq.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_pressure_continuous_from_same_local_projected_readback
