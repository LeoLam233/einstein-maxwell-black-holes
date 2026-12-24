import TOD6_OTHER_END_ACTUAL_COMPACT_TWO_LABEL_TAIL_LIMIT_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {A X : Type*} [TopologicalSpace X] [T2Space X]

theorem other_end_actual_compact_tail_converges_to_one_original_labeled_point
    (E : Set X) [T2Space (OriginalExteriorSideGerm (originalExteriorSideLabels E))] (l : Filter A) [NeBot l]
    (F : A → OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E))) (hK : IsCompact K)
    (hKmem : ∀ᶠ a in l, F a ∈ K)
    (hTail : ∀ S ∈ l, ∃ S' ∈ l, S' ⊆ S ∧ IsPreconnected (F '' S'))
    (p : X) (B : OriginalLocalExteriorBranchPair E p)
    (hp : Tendsto (fun a => (F a).point) l (𝓝 p)) :
    ∃ x ∈ K, x.point = p ∧ Tendsto F l (𝓝 x) := by
  let π := OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)
  have hPoint (x : OriginalExteriorSideGerm (originalExteriorSideLabels E)) (hx : MapClusterPt x l F) :
      x.point = p := by
    by_contra hn
    obtain ⟨U,V,hU,hV,hxU,hpV,hUV⟩ := t2_separation hn
    have hx' := MapClusterPt.continuousAt_comp
      (f:=π) OriginalExteriorSideGerm.point_continuous.continuousAt hx
    have hh := mapClusterPt_iff_frequently.mp hx' U (hU.mem_nhds hxU)
    obtain ⟨a,ha,hb⟩ := (hh.and_eventually (hp (hV.mem_nhds hpV))).exists
    exact (Set.disjoint_left.mp hUV) ha hb
  obtain ⟨u,huK,hu⟩ := hK.exists_mapClusterPt ((le_principal_iff).2 (mem_map.2 hKmem))
  have hpu := hPoint u hu
  by_cases hTwo : ∃ v : OriginalExteriorSideGerm (originalExteriorSideLabels E), v.point = p ∧ v ≠ u
  · obtain ⟨v,hpv,hvu⟩ := hTwo
    obtain ⟨x,hxK,hx,hlim⟩ := other_end_compact_connected_tail_has_one_of_two_label_limits l F K hK hKmem hTail
      u v (fun w _ hw => by
        rcases original_actual_separated_projection_no_three_distinct_labels E p B w u v
          (hPoint w hw) hpu hpv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hvu h.symm).elim)
    exact ⟨x,hxK,hx.elim (fun h => h.symm ▸ hpu) (fun h => h.symm ▸ hpv),hlim⟩
  · refine ⟨u,huK,hpu,hK.tendsto_nhds_of_unique_mapClusterPt hKmem ?_⟩
    intro v _ hv
    by_contra h
    exact hTwo ⟨v,hPoint v hv,h⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_compact_tail_converges_to_one_original_labeled_point