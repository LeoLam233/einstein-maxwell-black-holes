import TOD4_S1_ACTUAL_TEMPORAL_UNIT_CLOCK_PERSISTS_WIDENING

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A compact family of true central states has a common finite
tangent support window inside the same open widened state domain. -/
theorem actualS1_native_compact_zero_section_has_uniform_open_tube
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (K : Set X) (Kc : IsCompact K) (U : Set (X×E)) (Uo : IsOpen U)
    (Z : ∀ x∈K,(x,(0:E))∈U) :
    ∃ ε>0,∀ x∈K,∀ v : E,‖v‖≤ε→(x,v)∈U := by
  have H : K×ˢ({0}:Set E)⊆U := by
    rintro ⟨x,v⟩ ⟨X,V⟩
    have V0 : v=0 := mem_singleton_iff.mp V
    exact V0.symm ▸ Z x X
  obtain ⟨A,B,_,Bo,KA,B0,BAB⟩ := generalized_tube_lemma Kc isCompact_singleton Uo H
  have O : (0:E)∈B := B0 (mem_singleton _)
  obtain ⟨ε,ε0,E⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Bo.mem_nhds O)
  refine ⟨ε,ε0,?_⟩
  intro x X v V
  exact BAB ⟨KA X,E (by simpa only [mem_closedBall,dist_zero_right] using V)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_compact_zero_section_has_uniform_open_tube