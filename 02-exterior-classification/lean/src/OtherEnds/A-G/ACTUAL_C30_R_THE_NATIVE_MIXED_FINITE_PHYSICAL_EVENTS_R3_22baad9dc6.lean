import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_FITTED_NATIVE_CUT_OF_THE_ORIGINAL_RADIAL_TRUNCATION_PRODUCES_ONE_COMPACT_MIXED_EDGE_WITH_ALL_ITS_INTRINSIC_MARKS_AND_BOTH_CORNER_AXES_ON_ITS_OWN_SELECTED_SMOOTH_PHYSICAL_SECTION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- Components are taken in the separated finite edge of the actual section,
not in its ambient space-time image. Different labels projecting to the same
event are not identified. This argument still applies when the edge is empty.
The finite component index is produced from the real label windows. -/
theorem ClassificationInput.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(mark:ActualS1CompleteMarkedMixedFiniteEdge H G):
    let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let Ed:Set Z:=closure (actualS1OriginalInteriorLabels H G)∩{l|l.point∉H.outside}
    let F:=fun x:Ed=>connectedComponent x
    (range F).Finite ∧ (∀x:Ed,IsClopen (F x)∧IsCompact (F x)∧IsConnected (F x)∧
      ∃U:Set Z,IsOpen U ∧ x.val∈U∧Subtype.val ⁻¹' U⊆F x) ∧
      (∀x y:Ed,F x≠F y→Disjoint (F x) (F y)) ∧ (⋃x:Ed,F x)=univ:=by
  classical
  intro Z Ed F
  obtain ⟨kc,k,_,faces⟩:=mark
  let _ : CompactSpace Ed:=isCompact_iff_compactSpace.mp kc
  have patches(x:Ed):∃W:Set Z,IsOpen W∧x.val∈W∧IsPreconnected ((Subtype.val:Ed→Z) ⁻¹' W):=by
    obtain ⟨t,y,A,V,U,_,_,_,_,_,real,_,_⟩:=faces x
    let W:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
    obtain ⟨wo,wx,patch⟩:=real
    let S: Set Ed:=Subtype.val ⁻¹' W
    have same:(Subtype.val:Ed→Z) '' S=W∩Ed:=by
      ext z
      constructor
      · rintro ⟨u,h,rfl⟩;exact ⟨h,u.property⟩
      · rintro ⟨h,ez⟩;exact ⟨⟨z,ez⟩,h,rfl⟩
    have sc:IsPreconnected S:=Topology.IsInducing.subtypeVal.isPreconnected_image.mp (same.symm ▸ patch)
    exact ⟨W,wo,wx,sc⟩
  have localRoom(x:Ed):∃U:Set Z,IsOpen U∧x.val∈U∧Subtype.val ⁻¹' U⊆F x:=by
    obtain ⟨U,uo,xu,con⟩:=patches x
    exact ⟨U,uo,xu,con.subset_connectedComponent xu⟩
  have op(x:Ed):IsOpen (F x):=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U,uo,yu,inside⟩:=localRoom y
    have eq:F x=F y:=connectedComponent_eq hy
    rw [eq]
    exact Filter.mem_of_superset ((uo.preimage continuous_subtype_val).mem_nhds yu) inside
  have cover:(univ:Set Ed)⊆⋃x:Ed,F x:=fun x _=>mem_iUnion.mpr ⟨x,mem_connectedComponent⟩
  obtain ⟨t,sub⟩:=(isCompact_univ:IsCompact (univ:Set Ed)).elim_finite_subcover F op cover
  have few:(range F).Finite:=by
    apply (t.finite_toSet.image F).subset
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩:=mem_iUnion.mp (sub (mem_univ y))
    obtain ⟨xs,member⟩:=mem_iUnion.mp hx
    exact ⟨x,xs,connectedComponent_eq member⟩
  refine ⟨few,fun x=>⟨⟨isClosed_connectedComponent,op x⟩,isClosed_connectedComponent.isCompact,isConnected_connectedComponent,localRoom x⟩,?_,Set.Subset.antisymm (subset_univ _) cover⟩
  intro x y neq
  apply Set.disjoint_left.mpr
  intro z zx zy
  exact neq ((connectedComponent_eq zx).trans (connectedComponent_eq zy).symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
