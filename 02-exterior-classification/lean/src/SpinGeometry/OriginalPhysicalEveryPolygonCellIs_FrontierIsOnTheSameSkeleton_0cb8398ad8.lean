import C30RSeatSpin.OriginalPhysicalTheActualCompactAngularSurfaceHasItsOwnFiniteEmbeddedSkeletonWithExactPolygonComplementR3

/-! A finite disjoint polygon census on the original compact skeleton is
a census of actual complementary components. Each whole original cell
frontier lands in precisely the same physical skeleton. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

theorem each_open_preconnected_member_of_a_disjoint_open_cover_is_its_own_complementary_component
    {A : Set X} {tiles : Set (Set X)}
    (cover : A=⋃ W∈tiles,W)
    (different : tiles.PairwiseDisjoint id)
    (isOpenTile : ∀ W∈tiles,IsOpen W)
    {W : Set X} (hW : W∈tiles) (connected : IsPreconnected W) {q : X} (hq : q∈W) :
    connectedComponentIn A q=W := by
  let others := ⋃ U∈tiles \ {W},U
  have othersOpen : IsOpen others := isOpen_iUnion (fun U=>isOpen_iUnion (fun h=>isOpenTile U h.1))
  have separate : Disjoint W others := Set.disjoint_left.mpr (by
    intro z wz oz
    obtain ⟨U,hu⟩ := mem_iUnion.mp oz
    obtain ⟨u,zU⟩ := mem_iUnion.mp hu
    have unequal : W≠U := by
      intro same
      exact u.2 (same ▸ mem_singleton W)
    exact Set.disjoint_left.mp (different hW u.1 unequal) wz zU)
  have subW : W⊆A := by
    intro z zh
    rw [cover]
    exact mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨hW,zh⟩⟩
  have union : A⊆W∪others := by
    intro z hz
    rw [cover] at hz
    obtain ⟨U,hU⟩ := mem_iUnion.mp hz
    obtain ⟨u,zu⟩ := mem_iUnion.mp hU
    by_cases same : U=W
    · exact Or.inl (same ▸ zu)
    · exact Or.inr (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨⟨u,fun s=>same (mem_singleton_iff.mp s)⟩,zu⟩⟩)
  have c := connected.subset_connectedComponentIn hq subW
  exact le_antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpenTile W hW) othersOpen separate ((connectedComponentIn_subset A q).trans union) ⟨q,c hq,hq⟩) c

theorem ActualOriginalAngularPolygonAndEdgeCensus.every_actual_polygon_is_one_full_complement_component_and_its_entire_frontier_lies_on_the_native_graph
    {C : Set X} (Q : ActualOriginalAngularPolygonAndEdgeCensus C)
    (W : Set X) (hW : W∈Q.polygons) :
    let S := C∪⋃ U∈Q.cuts,closure U
    (∀q∈W,connectedComponentIn Sᶜ q=W) ∧ frontier W=closure W∩S := by
  intro S
  have study := Q.polygonPrice W hW
  have part : W⊆Sᶜ := by
    intro z hz
    rw [Q.skeleton_exact]
    exact mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨hW,hz⟩⟩
  refine ⟨fun q hq=>each_open_preconnected_member_of_a_disjoint_open_cover_is_its_own_complementary_component
    Q.skeleton_exact Q.differentPolygons (fun U h=>(Q.polygonPrice U h).1) hW study.2.2.1 hq,?_⟩
  ext z
  change (z∈closure W ∧ z∉interior W) ↔ (z∈closure W ∧ z∈S)
  rw [study.1.interior_eq]
  refine ⟨fun hz=>⟨hz.1,?_⟩,fun hz=>⟨hz.1,fun zw=>(part zw) hz.2⟩⟩
  by_contra notS
  have inUnion : z∈⋃ U∈Q.polygons,U := Q.skeleton_exact ▸ (show z∈Sᶜ from notS)
  obtain ⟨U,hU⟩ := mem_iUnion.mp inUnion
  obtain ⟨u,zu⟩ := mem_iUnion.mp hU
  have unequal : W≠U := by
    intro same
    exact hz.2 (same.symm ▸ zu)
  obtain ⟨x,xu,xw⟩ := (_root_.mem_closure_iff.mp hz.1) U (Q.polygonPrice U u).1 zu
  exact Set.disjoint_left.mp (Q.differentPolygons hW u unequal) xw xu

#print axioms each_open_preconnected_member_of_a_disjoint_open_cover_is_its_own_complementary_component
#print axioms ActualOriginalAngularPolygonAndEdgeCensus.every_actual_polygon_is_one_full_complement_component_and_its_entire_frontier_lies_on_the_native_graph
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
