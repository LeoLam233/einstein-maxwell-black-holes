import integration_tod3.SpinActualTheGenuineEdgeLinkOfTheRankedPhysicalMeshPaysItsCofacePathsAndLocalSpinCorrectionR2

/-! An actual triangle has a zero-sphere link. Each incident old
tetrahedron supplies its one remaining vertex. Every point in the
genuine link realization equals exactly one such vertex: its
positive coordinates have mass one and live in a singleton. Thus
the two adjacent native tetrahedra come from the zero-sphere itself,
not from an independent old-cell adjacency assumption. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem actual_spin_any_real_barycentric_point_carried_by_a_single_native_vertex_is_the_original_unit_vertex
    (x : J → ℝ) (j : J) (h : x ∈ actualSpinClosedBarycentricSimplex ({j}:Finset J)) :
    x = actualSpinPhysicalFaceBarycenter {j} := by
  have a : x j=1 := by
    have z : (∑ i,x i)=x j := by
      apply Finset.sum_eq_single j
      · intro i _ hi
        exact h.2.2 i (by simpa only [Finset.mem_singleton] using hi)
      · intro notIn
        exact (notIn (Finset.mem_univ _)).elim
    exact z.symm.trans h.2.1
  funext i
  by_cases eq : i=j
  · subst i
    simpa [actualSpinPhysicalFaceBarycenter] using a
  · rw [h.2.2 i (by simpa only [Finset.mem_singleton] using eq)]
    simp [actualSpinPhysicalFaceBarycenter,eq]

theorem actual_spin_each_native_triangle_with_its_true_zero_sphere_realization_has_exactly_two_incident_original_tetrahedra
    {K : Set (Finset J)} (pure : ∀ r ∈ K, ∃ t : ActualSpinRankedNativeCell K 4, r ⊆ t.val)
    (s : ActualSpinRankedNativeCell K 3)
    (zeroSphere : actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K s.val) ≃ Fin 2) :
    ∃ lo hi : ActualSpinRankedNativeCell K 4, lo ≠ hi ∧ ∀ t, s.val ⊆ t.val ↔ t=lo ∨ t=hi := by
  classical
  let V := {t : ActualSpinRankedNativeCell K 4 // s.val⊆t.val}
  let G := actualSpinSameFiniteGeometricLink K s.val
  let B := actualSpinBarycentricUnderlying G
  let cell : V → Finset J := fun v => v.val.val \ s.val
  have rank (v : V) : (cell v).card=1 := by
    change (v.val.val \ s.val).card=1
    rw [Finset.card_sdiff_of_subset v.property,v.val.property.2,s.property.2]
  let label : V → J := fun v => (Finset.card_eq_one.mp (rank v)).choose
  have cells (v : V) : cell v={label v} := (Finset.card_eq_one.mp (rank v)).choose_spec
  have belongs (v : V) : cell v ∈ G := by
    refine ⟨Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2),?_⟩
    change (v.val.val \ s.val) ∪ s.val ∈ K
    rw [Finset.sdiff_union_of_subset v.property]
    exact v.val.property.1
  have inj : Injective cell := by
    intro a b eq
    apply Subtype.ext
    apply Subtype.ext
    exact (Finset.sdiff_union_of_subset a.property).symm.trans
      ((congrArg (fun r => r∪s.val) eq).trans (Finset.sdiff_union_of_subset b.property))
  let j : V→B := fun v => actualSpinNativeClosedCellBarycenter G (cell v)
    (Finset.card_pos.mp (by rw [rank]; decide)) (belongs v)
  have same (v : V) : (j v).val = actualSpinPhysicalFaceBarycenter {label v} := by
    change actualSpinPhysicalFaceBarycenter (cell v) = _
    rw [cells v]
  have jm : Injective j := by
    intro a b h
    have row : actualSpinPhysicalFaceBarycenter {label a}=actualSpinPhysicalFaceBarycenter {label b} :=
      (same a).symm.trans ((congrArg Subtype.val h).trans (same b))
    apply inj
    rw [cells a,cells b]
    by_contra hn
    have hne : label a≠label b := fun hh => hn (congrArg (fun i : J => ({i}:Finset J)) hh)
    have val := congrFun row (label a)
    simp [actualSpinPhysicalFaceBarycenter,hne] at val
  have js : Surjective j := by
    intro y
    obtain ⟨u,ku,hy⟩ := y.property
    obtain ⟨t,ht⟩ := pure (u∪s.val) ku.2
    let v : V := ⟨t,fun _ h => ht (Finset.mem_union.mpr (Or.inr h))⟩
    have i : u⊆cell v := fun _ h => Finset.mem_sdiff.mpr
      ⟨ht (Finset.mem_union.mpr (Or.inl h)),Finset.disjoint_left.mp ku.1 h⟩
    have hC : y.val∈actualSpinClosedBarycentricSimplex (cell v) :=
      ⟨hy.1,hy.2.1,fun k no => hy.2.2 k (fun hx => no (i hx))⟩
    rw [cells v] at hC
    exact ⟨v,Subtype.ext ((same v).trans (actual_spin_any_real_barycentric_point_carried_by_a_single_native_vertex_is_the_original_unit_vertex y.val (label v) hC).symm)⟩
  let E : V ≃ Fin 2 := (Equiv.ofBijective j ⟨jm,js⟩).trans zeroSphere
  let lo : V := E.symm 0
  let hi : V := E.symm 1
  refine ⟨lo.val,hi.val,(fun e => (by decide : (0:Fin 2)≠1) (E.symm.injective (Subtype.ext e))),?_⟩
  intro t
  constructor
  · intro ht
    let v : V := ⟨t,ht⟩
    have e : E v=0 ∨ E v=1 := by
      have all (a:Fin 2):a=0 ∨ a=1:=by fin_cases a <;> simp
      exact all (E v)
    rcases e with z | o
    · exact Or.inl (congrArg Subtype.val (show v=lo from E.injective (z.trans (E.apply_symm_apply 0).symm)))
    · exact Or.inr (congrArg Subtype.val (show v=hi from E.injective (o.trans (E.apply_symm_apply 1).symm)))
  · rintro (rfl | rfl)
    · exact lo.property
    · exact hi.property

#print axioms actual_spin_any_real_barycentric_point_carried_by_a_single_native_vertex_is_the_original_unit_vertex
#print axioms actual_spin_each_native_triangle_with_its_true_zero_sphere_realization_has_exactly_two_incident_original_tetrahedra
end
end EMClassification.Tod3.SpinObstruction