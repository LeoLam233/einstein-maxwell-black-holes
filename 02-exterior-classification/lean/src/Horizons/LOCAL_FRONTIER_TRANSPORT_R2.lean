import TOD6_HORIZON_LOWER_SUBGRAPH_FRONTIER_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_frontier_congr_of_local_inverse
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {y : B} (f : A → B) (g : B → A)
    {P : Set A} {Q : Set B} (hP : IsOpen P) (hQ : IsOpen Q)
    (hxy : f x = y) (hF : Tendsto f (𝓝 x) (𝓝 y))
    (hG : Tendsto g (𝓝 y) (𝓝 x))
    (hInv : f ∘ g =ᶠ[𝓝 y] id)
    (hSide : ∀ᶠ u in 𝓝 x, f u ∈ Q ↔ u ∈ P) :
    x ∈ frontier P ↔ y ∈ frontier Q := by
  have hAt : y ∈ Q ↔ x ∈ P := by simpa only [hxy] using hSide.self_of_nhds
  have hf : map f (𝓝 x) = 𝓝 y := by
    apply le_antisymm hF
    have h' : map (f ∘ g) (𝓝 y) = 𝓝 y := (Filter.map_congr hInv).trans (Filter.map_id)
    rw [← h',← Filter.map_map]
    exact Filter.map_mono hG
  have hCl : x ∈ closure P ↔ y ∈ closure Q := by
    rw [mem_closure_iff_frequently,mem_closure_iff_frequently,← hf]
    change (∃ᶠ u in 𝓝 x, u ∈ P) ↔ (∃ᶠ u in 𝓝 x, f u ∈ Q)
    constructor
    · intro hu
      exact (hu.and_eventually hSide).mono (fun u hu => hu.2.mpr hu.1)
    · intro hu
      exact (hu.and_eventually hSide).mono (fun u hu => hu.2.mp hu.1)
  simp only [frontier,Set.mem_sdiff,hP.interior_eq,hQ.interior_eq,hCl,hAt]

end
end EMClassification
#print axioms EMClassification.horizon_frontier_congr_of_local_inverse
