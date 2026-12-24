import TOD6_HORIZON_ACTUAL_SEPARATED_CONNECTED_SIDE_OVERLAP_STABILITY

open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]

/-- Chart-independence of a genuine labelled exterior side follows
from cofinal connected refinements on both charts. A shared base
point alone is insufficient; the same open branch must accumulate. -/
theorem original_corner_mutual_connected_chart_refinements_same_label
    (p : X) (C C' D D' E : Set X)
    (hCC : IsOpen C) (hCC' : IsOpen C') (hDD : IsOpen D) (hDD' : IsOpen D')
    (hDisC : Disjoint C C') (hDisD : Disjoint D D')
    (hCE : C ⊆ E) (hDE : D ⊆ E)
    (OC OD : Set X) (hOC : OC ∈ 𝓝 p) (hOD : OD ∈ 𝓝 p)
    (hCoverC : E ∩ OC ⊆ C ∪ C') (hCoverD : E ∩ OD ⊆ D ∪ D')
    (hConnC : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (C∩V))
    (hConnD : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (D∩V))
    (hMeet : p ∈ closure (C∩D)) :
    𝓝[C] p = 𝓝[D] p := by
  obtain ⟨VC,hVC,hSubC,hCoC⟩ := hConnC OD hOD
  obtain ⟨VD,hVD,hSubD,hCoD⟩ := hConnD OC hOC
  have hcV : (C∩VC) ⊆ D∪D' := fun _ h => hCoverD ⟨hCE h.1,hSubC h.2⟩
  have hdV : (D∩VD) ⊆ C∪C' := fun _ h => hCoverC ⟨hDE h.1,hSubD h.2⟩
  have next (V : Set X) (hV : V ∈ 𝓝 p) : ∃ x ∈ V, x ∈ C∩D := mem_closure_iff_nhds.mp hMeet V hV
  obtain ⟨x,hxV,hxC,hxD⟩ := next VC hVC
  obtain ⟨y,hyV,hyC,hyD⟩ := next VD hVD
  have hCD : C ∩ VC ⊆ D := by
    rcases original_connected_exterior_patch_selects_one_of_two_sides (C∩VC) D D'
        hCoC hDD hDD' hDisD hcV with h|h
    · exact h
    · exact (disjoint_left.mp hDisD hxD (h ⟨hxC,hxV⟩)).elim
  have hDC : D ∩ VD ⊆ C := by
    rcases original_connected_exterior_patch_selects_one_of_two_sides (D∩VD) C C'
        hCoD hCC hCC' hDisC hdV with h|h
    · exact h
    · exact (disjoint_left.mp hDisC hyC (h ⟨hyD,hyV⟩)).elim
  have hDm : D ∈ 𝓝[C] p :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨VC,hVC,fun x hx => hCD ⟨hx.2,hx.1⟩⟩
  have hCm : C ∈ 𝓝[D] p :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨VD,hVD,fun x hx => hDC ⟨hx.2,hx.1⟩⟩
  exact le_antisymm (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hDm))
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hCm))

end EMClassification
#print axioms EMClassification.original_corner_mutual_connected_chart_refinements_same_label
