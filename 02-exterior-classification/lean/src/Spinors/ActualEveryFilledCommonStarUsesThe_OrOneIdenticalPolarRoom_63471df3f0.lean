import integration_tod3.SpinActualFiniteStarMarkingProducesPhysicalGoodIntersectionsAndGenuineFaceSamples

/-! The original open manifold, not a Riemannian metric on the
artificial cap, is used for the frame. A star reaching one added
center can only have been subordinated to that center's genuine
polar room. Every star in a common intersection reaching a center
therefore has the same polar-room label. Away from the centers the
common star is exactly the old one, by the original open embedding. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {X B J I P : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [Fintype J] [DecidableEq J]

private theorem actualSpinClosedCapOldRoomHomeomorphism
    (old : X→B) (olde : IsOpenEmbedding old) (U : Set B) (op : IsOpen U)
    (ne : U.Nonempty) (all : U ⊆ range old) :
    ∃ h : (old ⁻¹' U) ≃ₜ U, ∀ x,(h x).val=old x.val := by
  classical
  obtain ⟨z,hz⟩ := ne
  obtain ⟨x,_⟩ := all hz
  letI : Nonempty X := ⟨x⟩
  let E := olde.toOpenPartialHomeomorph old
  let S : Set X := old ⁻¹' U
  let F := E.restr S
  have Sop : IsOpen S := op.preimage olde.continuous
  have Eread (x : X) : E x=old x := congrFun (olde.toOpenPartialHomeomorph_apply old) x
  have Es : E.source=univ := olde.toOpenPartialHomeomorph_source old
  have Ei (x : X) : E.symm (old x)=x := by
    rw [←Eread x]
    exact E.left_inv (Es.symm ▸ mem_univ x)
  have Ecover : E.target=range old := olde.toOpenPartialHomeomorph_target old
  have Fs : F.source=S := by
    change (E.restr S).source=S
    rw [OpenPartialHomeomorph.restr_source,Es,Sop.interior_eq,univ_inter]
  have Ft : F.target=U := by
    change (E.restr S).target=U
    rw [OpenPartialHomeomorph.restr_target,Ecover,Sop.interior_eq]
    ext y
    change (y∈range old ∧ old (E.symm y)∈U) ↔ y∈U
    constructor
    · rintro ⟨⟨p,rfl⟩,h⟩
      rwa [Ei] at h
    · intro h
      refine ⟨all h,?_⟩
      obtain ⟨p,rfl⟩ := all h
      rwa [Ei]
  let h : S ≃ₜ U := (Homeomorph.setCongr Fs.symm).trans
    (F.toHomeomorphSourceTarget.trans (Homeomorph.setCongr Ft))
  exact ⟨h,fun p=>Eread p.val⟩

theorem actual_spin_a_subordinate_filled_star_selects_its_actual_old_room_or_its_unique_original_center
    (old : X → B) (center : I → B) (U : J → Set B)
    (W : P → Set B) (V : I → Set B)
    (punctured : (range old)ᶜ = range center)
    (ordinary : ∀ p, W p ⊆ range old) (own : ∀ i, center i ∈ V i)
    (sep : Pairwise (fun i j => Disjoint (V i) (V j)))
    (mesh : ∀ j, (∃ p, U j ⊆ W p) ∨ ∃ i, U j ⊆ V i) :
    ∃ mark : J → (P ⊕ I),
      (∀ j, U j ⊆ Sum.elim W V (mark j)) ∧
      (∀ j i, center i ∈ U j → mark j = .inr i) := by
  have choice (j : J) : ∃ m : P ⊕ I, U j ⊆ Sum.elim W V m := by
    rcases mesh j with ⟨p,hp⟩ | ⟨i,hi⟩
    · exact ⟨.inl p,hp⟩
    · exact ⟨.inr i,hi⟩
  choose mark incl using choice
  have added (i : I) : center i ∉ range old := by
    have e : center i ∈ (range old)ᶜ := punctured.symm ▸ mem_range_self i
    exact e
  refine ⟨mark,incl,?_⟩
  intro j i hit
  have h := incl j hit
  rcases k : mark j with p | l
  · rw [k] at h
    exact (added i (ordinary p h)).elim
  · rw [k] at h
    have eq : i = l := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) (own i) h
    rw [eq]

theorem actual_spin_the_filled_common_star_either_is_an_exact_restriction_of_the_original_open_embedding_or_has_one_shared_physical_polar_room
    (old : X → B) (oldEmbedding : IsOpenEmbedding old) (center : I → B)
    (punctured : (range old)ᶜ = range center)
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K)
    (mark : J → (P ⊕ I))
    (same : ∀ j i, center i ∈ actualSpinPhysicalOpenStar K e {j} → mark j = .inr i)
    (t : Finset J) (ht : t.Nonempty) (hne : (actualSpinPhysicalOpenStar K e t).Nonempty) :
    let U := actualSpinPhysicalOpenStar K e t
    let Uold := old ⁻¹' U
    IsOpen Uold ∧
      ((∃ h : Uold ≃ₜ U, (∀ x, (h x).val = old x.val) ∧
          ContractibleSpace Uold ∧ SimplyConnectedSpace Uold) ∨
       ∃ i, center i ∈ U ∧ ∀ j ∈ t, mark j = .inr i) := by
  intro U Uold
  obtain ⟨op,C,S,_⟩ :=
    actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K e t ht hne
  refine ⟨op.preimage oldEmbedding.continuous,?_⟩
  by_cases unfilled : U ⊆ range old
  · obtain ⟨h,read⟩ := actualSpinClosedCapOldRoomHomeomorphism old oldEmbedding U op hne unfilled
    letI : ContractibleSpace U := C
    letI : SimplyConnectedSpace U := S
    exact Or.inl ⟨h,read,h.contractibleSpace,h.toHomotopyEquiv.simplyConnectedSpace⟩
  · change ¬ ∀ z, z ∈ U → z ∈ range old at unfilled
    push_neg at unfilled
    obtain ⟨z,inU,notOld⟩ := unfilled
    have hz : z ∈ range center := punctured ▸ (show z ∈ (range old)ᶜ from notOld)
    obtain ⟨i,rfl⟩ := hz
    refine Or.inr ⟨i,inU,?_⟩
    intro j hj
    apply same j i
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact inU j hj

theorem actual_spin_each_nonempty_exact_filled_common_star_samples_one_genuine_original_point
    (old : X → B) (dense : DenseRange old)
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K)
    (t : Finset J) (ht : t.Nonempty) (hne : (actualSpinPhysicalOpenStar K e t).Nonempty) :
    ∃ x : X, old x ∈ actualSpinPhysicalOpenStar K e t := by
  obtain ⟨op,_,_,_⟩ :=
    actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K e t ht hne
  obtain ⟨z,hz⟩ := hne
  obtain ⟨y,hy,⟨x,rfl⟩⟩ := mem_closure_iff.mp (dense z) _ op hz
  exact ⟨x,hy⟩

#print axioms actual_spin_a_subordinate_filled_star_selects_its_actual_old_room_or_its_unique_original_center
#print axioms actual_spin_the_filled_common_star_either_is_an_exact_restriction_of_the_original_open_embedding_or_has_one_shared_physical_polar_room
#print axioms actual_spin_each_nonempty_exact_filled_common_star_samples_one_genuine_original_point
end
end EMClassification.Tod3.SpinObstruction
