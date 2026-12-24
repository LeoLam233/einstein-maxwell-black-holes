import integration_tod3.SpinActualTheActualFiniteMeshUsesItsRankOrderedTriangleAndTetrahedronIncidencesR2

/-! These operators are the three-edge and four-face sums used by
the real quaternion defect, and at the same time literal coface
incidence in the closed geometric mesh. There is no new chain
complex or separate edge equality to choose when passing from
the original halo to its sphere link. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8700000

variable {J : Type*} [Fintype J] [LinearOrder J]

local instance actualSpinRankedCellsAreFinite (K : Set (Finset J)) (n : ℕ) :
    Fintype (ActualSpinRankedNativeCell K n) := Fintype.ofFinite _

def actualSpinRankedEdgeName {K : Set (Finset J)} (base : ActualSpinRankedNativeCell K 2) (i j : J) :
    ActualSpinRankedNativeCell K 2 := by
  classical
  exact if h : ({i,j}:Finset J) ∈ K ∧ ({i,j}:Finset J).card=2 then ⟨{i,j},h⟩ else base

theorem actual_spin_the_named_edge_of_two_actual_distinct_vertices_of_any_true_simplex_is_its_literal_pair
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (base : ActualSpinRankedNativeCell K 2) {s : Finset J} (ks : s ∈ K)
    {i j : J} (ii : i ∈ s) (jj : j ∈ s) (ne : i ≠ j) :
    (actualSpinRankedEdgeName base i j).val = {i,j} := by
  classical
  have sb : ({i,j}:Finset J) ⊆ s := Finset.insert_subset_iff.mpr ⟨ii,Finset.singleton_subset_iff.mpr jj⟩
  have cc : ({i,j}:Finset J).card=2 := by simp [ne]
  unfold actualSpinRankedEdgeName
  rw [dif_pos ⟨down _ _ ks sb (Finset.insert_nonempty ..),cc⟩]

private theorem realRankImage {K : Set (Finset J)} {n : ℕ} (f : ActualSpinRankedNativeCell K n) :
    Finset.univ.image (actualSpinOrderedNativeCell f)=f.val := by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _
  · intro h
    let x : ↥f.val:=⟨a,h⟩
    let S:=actualSpinLowerVertexRankOrderIso f.val f.property.2
    exact Finset.mem_image.mpr ⟨S x,Finset.mem_univ _,congrArg Subtype.val (S.symm_apply_apply x)⟩

theorem actual_spin_two_ordered_vertices_are_exactly_the_same_actual_ranked_edge
    {K : Set (Finset J)} (e : ActualSpinRankedNativeCell K 2) :
    e.val = {actualSpinOrderedNativeCell e 0,actualSpinOrderedNativeCell e 1} := by
  classical
  conv_lhs => rw [←realRankImage e]
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    fin_cases i <;> simp
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩

theorem actual_spin_three_ordered_vertices_are_exactly_the_same_actual_ranked_triangle
    {K : Set (Finset J)} (f : ActualSpinRankedNativeCell K 3) :
    f.val = {actualSpinOrderedNativeCell f 0,actualSpinOrderedNativeCell f 1,actualSpinOrderedNativeCell f 2} := by
  classical
  conv_lhs => rw [←realRankImage f]
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    fin_cases i <;> simp
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩

theorem actual_spin_the_same_triangle_row_is_the_sum_of_its_three_actual_single_vertex_deletions
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (b : ActualSpinRankedNativeCell K 2) (f : ActualSpinRankedNativeCell K 3) :
    actualSpinNativeTriangleEdgeRow (fun t : ActualSpinRankedNativeCell K 3 => actualSpinOrderedNativeCell t)
      (actualSpinRankedEdgeName b) f =
      ∑ i : Fin 3, Pi.single (actualSpinDeleteNativeCellVertex down (by decide : 0<2) f i) (1:ZMod 2) := by
  classical
  let v := actualSpinOrderedNativeCell f
  let d := actualSpinDeleteNativeCellVertex down (by decide : 0<2) f
  have name (i j : Fin 3) (ne : i ≠ j) : (actualSpinRankedEdgeName b (v i) (v j)).val = {v i,v j} :=
    actual_spin_the_named_edge_of_two_actual_distinct_vertices_of_any_true_simplex_is_its_literal_pair down b f.property.1
      (actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _) (actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _) (fun h => ne (v.injective h))
  have D (i : Fin 3) : (d i).val = {v (i.succAbove 0),v (i.succAbove 1)} := by
    rw [actual_spin_two_ordered_vertices_are_exactly_the_same_actual_ranked_edge (d i)]
    have h : (actualSpinOrderedNativeCell (d i) : Fin 2 → J) = v ∘ i.succAbove :=
      actual_spin_the_order_of_a_true_face_deleted_from_one_native_cell_is_its_original_order_without_that_vertex
        down (by decide : 0<2) f i
    change {((actualSpinOrderedNativeCell (d i)) : Fin 2 → J) 0,
      ((actualSpinOrderedNativeCell (d i)) : Fin 2 → J) 1} = _
    exact congrArg (fun w : Fin 2 → J => ({w 0,w 1}:Finset J)) h
  have d₀ : actualSpinRankedEdgeName b (v 1) (v 2)=d 0 := Subtype.ext ((name 1 2 (by decide)).trans (D 0).symm)
  have d₁ : actualSpinRankedEdgeName b (v 0) (v 2)=d 1 := Subtype.ext ((name 0 2 (by decide)).trans (D 1).symm)
  have d₂ : actualSpinRankedEdgeName b (v 0) (v 1)=d 2 := Subtype.ext ((name 0 1 (by decide)).trans (D 2).symm)
  change (Pi.single (actualSpinRankedEdgeName b (v 0) (v 1)) 1+
    Pi.single (actualSpinRankedEdgeName b (v 1) (v 2)) 1+
    Pi.single (actualSpinRankedEdgeName b (v 0) (v 2)) 1 : ActualSpinRankedNativeCell K 2 → ZMod 2) = ∑ i, (Pi.single (d i) (1:ZMod 2) : ActualSpinRankedNativeCell K 2 → ZMod 2)
  rw [d₀,d₁,d₂,Fin.sum_univ_three]
  abel

def actualSpinRankedNativeD₂ {K : Set (Finset J)} (b : ActualSpinRankedNativeCell K 2) :
    (ActualSpinRankedNativeCell K 3 → ZMod 2) →ₗ[ZMod 2] (ActualSpinRankedNativeCell K 2 → ZMod 2) :=
  actualSpinNativeTriangleBoundary (fun f : ActualSpinRankedNativeCell K 3 => actualSpinOrderedNativeCell f)
    (actualSpinRankedEdgeName b)

def actualSpinRankedNativeD₃ {K : Set (Finset J)}
    (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K) :
    (ActualSpinRankedNativeCell K 4 → ZMod 2) →ₗ[ZMod 2] (ActualSpinRankedNativeCell K 3 → ZMod 2) :=
  actualSpinNativeTetrahedralBoundary (fun t : ActualSpinRankedNativeCell K 4 => actualSpinDeleteNativeCellVertex down (by decide : 0<3) t)

theorem actual_spin_both_ranked_chain_rows_read_genuine_coface_inclusion_and_their_composition_is_zero
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (b : ActualSpinRankedNativeCell K 2) :
    (∀ w e, actualSpinRankedNativeD₂ b w e = ∑ f : ActualSpinRankedNativeCell K 3, if e.val ⊆ f.val then w f else 0) ∧
    (∀ z f, actualSpinRankedNativeD₃ down z f = ∑ t : ActualSpinRankedNativeCell K 4, if f.val ⊆ t.val then z t else 0) ∧
    ∀ z, actualSpinRankedNativeD₂ b (actualSpinRankedNativeD₃ down z)=0 := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro w e
    change (∑ f, w f * actualSpinNativeTriangleEdgeRow (fun t : ActualSpinRankedNativeCell K 3 => actualSpinOrderedNativeCell t)
      (actualSpinRankedEdgeName b) f e)=_
    apply Finset.sum_congr rfl
    intro f _
    rw [actual_spin_the_same_triangle_row_is_the_sum_of_its_three_actual_single_vertex_deletions down b f,Finset.sum_apply,
      actual_spin_one_native_codimension_one_incidence_is_the_literal_coface_indicator down (by decide : 0<2) f e]
    split_ifs <;> simp
  · intro z f
    change (∑ t, z t * ((∑ i : Fin 4,
      (Pi.single (actualSpinDeleteNativeCellVertex down (by decide : 0<3) t i) (1:ZMod 2) : ActualSpinRankedNativeCell K 3 → ZMod 2)) f))=_
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_apply,actual_spin_one_native_codimension_one_incidence_is_the_literal_coface_indicator down (by decide : 0<3) t f]
    split_ifs <;> simp
  · intro z
    exact actual_spin_four_native_faces_force_boundary_squared_zero_on_the_full_marked_chain
      (fun t : ActualSpinRankedNativeCell K 4 => actualSpinOrderedNativeCell t)
      (fun t i => actualSpinDeleteNativeCellVertex down (by decide : 0<3) t i)
      (fun f : ActualSpinRankedNativeCell K 3 => actualSpinOrderedNativeCell f) (actualSpinRankedEdgeName b)
      (actual_spin_the_true_four_face_boundary_uses_its_own_ordered_three_vertex_rows down) z

#print axioms actual_spin_the_same_triangle_row_is_the_sum_of_its_three_actual_single_vertex_deletions
#print axioms actual_spin_both_ranked_chain_rows_read_genuine_coface_inclusion_and_their_composition_is_zero
end
end EMClassification.Tod3.SpinObstruction