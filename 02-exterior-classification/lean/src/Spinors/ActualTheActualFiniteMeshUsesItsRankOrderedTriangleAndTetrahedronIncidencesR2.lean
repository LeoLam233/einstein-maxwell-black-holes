import integration_tod3.SpinActualMarkedFourFacesAndSixEdgesForceTheGenuineBoundarySquaredIdentity
import integration_tod3.SpinActualTheLowerSetCardinalRanksCanonicallyListEachGenuineFiniteFace

/-! The ranked native cells are subtypes of the very same geometric
mesh. Enumerate a cell by its increasing vertex order and delete
one vertex literally. The induced face order is the inherited
order; the linear incidence maps therefore use the actual geometry's
faces, and the original six-edge cancellation needs no extra list. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7300000

variable {J : Type*} [LinearOrder J]

abbrev ActualSpinRankedNativeCell (K : Set (Finset J)) (n : ℕ) := {s : Finset J // s ∈ K ∧ s.card=n}

def actualSpinOrderedNativeCell {K : Set (Finset J)} {n : ℕ} (s : ActualSpinRankedNativeCell K n) : Fin n ↪o J :=
  actualSpinFiniteFaceIncreasingVertices s.val s.property.2

def actualSpinDeleteNativeCellVertex {K : Set (Finset J)}
    (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    {n : ℕ} (np : 0<n) (s : ActualSpinRankedNativeCell K (n+1)) (i : Fin (n+1)) :
    ActualSpinRankedNativeCell K n := by
  let a := actualSpinOrderedNativeCell s i
  have am : a ∈ s.val := actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _
  have card : (s.val.erase a).card = n := by
    simpa only [Finset.card_erase_of_mem am,s.property.2] using (show n+1-1=n by omega)
  have ne : (s.val.erase a).Nonempty := Finset.card_pos.mp (by rwa [card])
  exact ⟨s.val.erase a,down _ _ s.property.1 (Finset.erase_subset _ _) ne,card⟩

theorem actual_spin_the_order_of_a_true_face_deleted_from_one_native_cell_is_its_original_order_without_that_vertex
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    {n : ℕ} (np : 0<n) (s : ActualSpinRankedNativeCell K (n+1)) (i : Fin (n+1)) :
    (actualSpinOrderedNativeCell (actualSpinDeleteNativeCellVertex down np s i) : Fin n → J) =
      actualSpinOrderedNativeCell s ∘ i.succAbove := by
  let f := actualSpinDeleteNativeCellVertex down np s i
  symm
  funext j
  refine actual_spin_any_increasing_native_listing_of_the_same_cardinality_is_the_single_rank_listing f.val f.property.2 _ ?_ ?_ j
  · intro j
    change actualSpinOrderedNativeCell s (i.succAbove j) ∈ s.val.erase (actualSpinOrderedNativeCell s i)
    exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j ((actualSpinOrderedNativeCell s).injective h),
      actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _⟩
  · exact (actualSpinOrderedNativeCell s).strictMono.comp (Fin.strictMono_succAbove i)

theorem actual_spin_the_true_four_face_boundary_uses_its_own_ordered_three_vertex_rows
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (t : ActualSpinRankedNativeCell K 4) (i : Fin 4) :
    (actualSpinOrderedNativeCell (actualSpinDeleteNativeCellVertex down (by decide : 0<3) t i) : Fin 3 → J) =
      actualSpinTetrahedronFaceVertices (actualSpinOrderedNativeCell t) i := by
  rw [actual_spin_the_order_of_a_true_face_deleted_from_one_native_cell_is_its_original_order_without_that_vertex]
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem actual_spin_every_true_codimension_one_cell_inside_one_native_cell_is_deleted_at_its_unique_missing_vertex
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    {n : ℕ} (np : 0<n) (s : ActualSpinRankedNativeCell K (n+1)) (t : ActualSpinRankedNativeCell K n)
    (inc : t.val ⊆ s.val) :
    ∃! i, actualSpinDeleteNativeCellVertex down np s i = t := by
  have count : (s.val \ t.val).card=1 := by
    simpa only [Finset.card_sdiff_of_subset inc,s.property.2,t.property.2] using (show n+1-n=1 by omega)
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp count
  have am : a ∈ s.val := (Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)).1
  have an : a ∉ t.val := (Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)).2
  let i := ((actualSpinLowerVertexRankOrderIso s.val s.property.2).symm).symm ⟨a,am⟩
  have row : actualSpinOrderedNativeCell s i = a :=
    congrArg Subtype.val (((actualSpinLowerVertexRankOrderIso s.val s.property.2).symm).apply_symm_apply ⟨a,am⟩)
  have eq : actualSpinDeleteNativeCellVertex down np s i = t := by
    apply Subtype.ext
    change s.val.erase (actualSpinOrderedNativeCell s i) = t.val
    rw [row]
    apply (Finset.eq_of_subset_of_card_le (s := t.val) (t := s.val.erase a) ?_ ?_).symm
    · intro k hk
      exact Finset.mem_erase.mpr ⟨fun h => an (h ▸ hk),inc hk⟩
    · simpa only [Finset.card_erase_of_mem am,s.property.2,t.property.2] using (show n+1-1≤n by omega)
  refine ⟨i,eq,?_⟩
  intro j hj
  have dj : s.val.erase (actualSpinOrderedNativeCell s j) = t.val := congrArg Subtype.val hj
  have x : actualSpinOrderedNativeCell s j ∈ s.val \ t.val := by
    refine Finset.mem_sdiff.mpr ⟨actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _,?_⟩
    rw [←dj]
    simp
  rw [ha,Finset.mem_singleton,←row] at x
  exact (actualSpinOrderedNativeCell s).injective x

theorem actual_spin_one_native_codimension_one_incidence_is_the_literal_coface_indicator
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    {n : ℕ} (np : 0<n) (s : ActualSpinRankedNativeCell K (n+1)) (t : ActualSpinRankedNativeCell K n) :
    (∑ i : Fin (n+1), (Pi.single (actualSpinDeleteNativeCellVertex down np s i) (1:ZMod 2) : ActualSpinRankedNativeCell K n → ZMod 2) t) =
      if t.val ⊆ s.val then 1 else 0 := by
  classical
  by_cases inside : t.val ⊆ s.val
  · obtain ⟨i,hi,unique⟩ := actual_spin_every_true_codimension_one_cell_inside_one_native_cell_is_deleted_at_its_unique_missing_vertex down np s t inside
    rw [if_pos inside,Finset.sum_eq_single i]
    · rw [hi,Pi.single_eq_same]
    · intro j _ ne
      have neq : actualSpinDeleteNativeCellVertex down np s j ≠ t := fun h => ne (unique j h)
      simp [Pi.single_apply,neq,Ne.symm neq]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · rw [if_neg inside]
    apply Finset.sum_eq_zero
    intro i _
    have bad : actualSpinDeleteNativeCellVertex down np s i ≠ t := by
      intro eq
      apply inside
      rw [←eq]
      exact Finset.erase_subset _ _
    simp [Pi.single_apply,bad,Ne.symm bad]

#print axioms actual_spin_the_order_of_a_true_face_deleted_from_one_native_cell_is_its_original_order_without_that_vertex
#print axioms actual_spin_the_true_four_face_boundary_uses_its_own_ordered_three_vertex_rows
#print axioms actual_spin_every_true_codimension_one_cell_inside_one_native_cell_is_deleted_at_its_unique_missing_vertex
#print axioms actual_spin_one_native_codimension_one_incidence_is_the_literal_coface_indicator
end
end EMClassification.Tod3.SpinObstruction