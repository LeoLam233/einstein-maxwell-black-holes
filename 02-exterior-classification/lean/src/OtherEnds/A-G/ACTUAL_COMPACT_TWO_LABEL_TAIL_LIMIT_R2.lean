import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X A : Type*} [TopologicalSpace X] [T2Space X]

/-- An actual lift confined to a compact annulus cannot alternate between
the two labels over its limiting projected point. The connected tail
refinement is later supplied by continuous subarcs. -/
theorem other_end_compact_connected_tail_has_one_of_two_label_limits
    (l : Filter A) [NeBot l] (F : A → X) (K : Set X) (hK : IsCompact K)
    (hKmem : ∀ᶠ a in l, F a ∈ K)
    (hTail : ∀ S ∈ l, ∃ S' ∈ l, S' ⊆ S ∧ IsPreconnected (F '' S'))
    (p q : X)
    (hpq : ∀ x ∈ K, MapClusterPt x l F → x = p ∨ x = q) :
    ∃ x ∈ K, (x = p ∨ x = q) ∧ Tendsto F l (𝓝 x) := by
  obtain ⟨x,hxK,hx⟩ := hK.exists_mapClusterPt ((le_principal_iff).2 (mem_map.2 hKmem))
  refine ⟨x,hxK,hpq x hxK hx,hK.tendsto_nhds_of_unique_mapClusterPt hKmem ?_⟩
  intro y hyK hy
  by_contra hne
  obtain ⟨U,V,hU,hV,hpU,hqV,hDis⟩ := t2_separation hne
  have hcover (z : X) (hzK : z ∈ K) (hz : MapClusterPt z l F) : z ∈ ({y,x} : Set X) := by
    have hz' := hpq z hzK hz
    rcases hpq y hyK hy with hy' | hy' <;> rcases hpq x hxK hx with hx' | hx'
    · exact (hne (hy'.trans hx'.symm)).elim
    · rcases hz' with hh|hh
      · exact Or.inl (hh.trans hy'.symm)
      · exact Or.inr (hh.trans hx'.symm)
    · rcases hz' with hh|hh
      · exact Or.inr (hh.trans hx'.symm)
      · exact Or.inl (hh.trans hy'.symm)
    · exact (hne (hy'.trans hx'.symm)).elim
  have hUV : U∪V ∈ 𝓝ˢ ({y,x} : Set X) := (hU.union hV).mem_nhdsSet.mpr (by
    intro z hz
    rcases hz with hz|hz
    · exact Or.inl (hz.symm ▸ hpU)
    · have hh : z = x := mem_singleton_iff.mp hz
      exact Or.inr (hh.symm ▸ hqV))
  let S := F ⁻¹' (U∪V)
  have hSm : S ∈ l := hK.tendsto_nhdsSet_of_mapClusterPt hKmem hcover hUV
  obtain ⟨S',hS',hSs,hConn⟩ := hTail S hSm
  have hImage : F '' S' ⊆ U∪V := fun _ hz => by
    obtain ⟨a,ha,rfl⟩ := hz
    exact hSs ha
  have hyHit := mapClusterPt_iff_frequently.mp hy U (hU.mem_nhds hpU)
  have hxHit := mapClusterPt_iff_frequently.mp hx V (hV.mem_nhds hqV)
  rcases hConn.subset_or_subset hU hV hDis hImage with ha|ha
  · obtain ⟨a,hav,has⟩ := (hxHit.and_eventually hS').exists
    exact (Set.disjoint_left.mp hDis) (ha ⟨a,has,rfl⟩) hav
  · obtain ⟨a,hau,has⟩ := (hyHit.and_eventually hS').exists
    exact (Set.disjoint_left.mp hDis) hau (ha ⟨a,has,rfl⟩)

end
end EMClassification
#print axioms EMClassification.other_end_compact_connected_tail_has_one_of_two_label_limits