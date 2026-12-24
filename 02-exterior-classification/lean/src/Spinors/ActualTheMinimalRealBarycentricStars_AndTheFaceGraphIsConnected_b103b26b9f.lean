import integration_tod3.SpinActualPhysicalDualStarDoubleCoverFromFiniteIncidentTetrahedra
import integration_tod3.SpinActualFiniteStarMarkingProducesPhysicalGoodIntersectionsAndGenuineFaceSamples

/-! The actual positive coordinates of a point identify its minimal
face. Its small open star meets precisely the same closed cofaces;
it never acquires a different tetrahedron. This reduces the real
local incidence test to the adjacent combinatorial link. The second
result promotes connected incident links in a connected realization
to connectedness of its true face-adjacency graph. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5300000

variable {J : Type*} [Fintype J] [DecidableEq J]

def actualSpinRealPositiveSupport (x : J → ℝ) : Finset J :=
  Finset.univ.filter (fun i => 0 < x i)

theorem actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface
    (K : Set (Finset J)) (x : actualSpinBarycentricUnderlying K) (s : Finset J) :
    actualSpinRealPositiveSupport x.val ⊆ s ↔ x.val ∈ actualSpinClosedBarycentricSimplex s := by
  obtain ⟨a,_,ha⟩ := x.property
  constructor
  · intro hs
    refine ⟨ha.1,ha.2.1,fun i hi => ?_⟩
    have n : ¬ 0 < x.val i := fun h => hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact le_antisymm (not_lt.mp n) (ha.1 i)
  · intro h i hi
    by_contra dis
    exact (not_lt_of_ge (le_of_eq (h.2.2 i dis))) ((Finset.mem_filter.mp hi).2)

theorem actual_spin_original_barycentric_minimum_support_is_nonempty
    (K : Set (Finset J)) (x : actualSpinBarycentricUnderlying K) :
    (actualSpinRealPositiveSupport x.val).Nonempty := by
  obtain ⟨a,_,ha⟩ := x.property
  by_contra n
  have nul : ∀ i, x.val i = 0 := by
    intro i
    refine le_antisymm (not_lt.mp (fun hi => n ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)) (ha.1 i)
  have mass : (∑ i, x.val i)=1 := ha.2.1
  simp only [nul,Finset.sum_const_zero,zero_ne_one] at mass

def actualSpinSmallPhysicalStarAt (K : Set (Finset J)) (x : actualSpinBarycentricUnderlying K) :
    Set (actualSpinBarycentricUnderlying K) :=
  actualSpinPhysicalOpenStar K (Homeomorph.refl _) (actualSpinRealPositiveSupport x.val)

theorem actual_spin_the_small_native_star_at_one_barycentric_point_has_exactly_its_own_closed_coface_incidence
    (K : Set (Finset J)) (x : actualSpinBarycentricUnderlying K) :
    let U := actualSpinSmallPhysicalStarAt K x
    x ∈ U ∧ IsOpen U ∧ ∀ s t : Finset J,
      (∃ y ∈ U, y.val ∈ actualSpinClosedBarycentricSimplex s ∧ y.val ∈ actualSpinClosedBarycentricSimplex t) ↔
        x.val ∈ actualSpinClosedBarycentricSimplex s ∧ x.val ∈ actualSpinClosedBarycentricSimplex t := by
  intro U
  have xx : x ∈ U := fun i hi => (Finset.mem_filter.mp hi).2
  have op : IsOpen U :=
    (actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible
      K (Homeomorph.refl _) (actualSpinRealPositiveSupport x.val)
      (actual_spin_original_barycentric_minimum_support_is_nonempty K x) ⟨x,xx⟩).1
  refine ⟨xx,op,?_⟩
  intro s t
  constructor
  · rintro ⟨y,hy,ys,yt⟩
    have sub : actualSpinRealPositiveSupport x.val ⊆ actualSpinRealPositiveSupport y.val :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy i hi⟩
    exact ⟨(actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x s).mp
      (sub.trans ((actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K y s).mpr ys)),
      (actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x t).mp
      (sub.trans ((actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K y t).mpr yt))⟩
  · intro h
    exact ⟨x,xx,h⟩

variable {B C F : Type*} [TopologicalSpace B] [PreconnectedSpace B] [Fintype C]

theorem actual_spin_a_connected_physical_realization_with_connected_incident_links_has_one_global_face_adjacency_component
    (K : C → Set B) (closed : ∀ t, IsClosed (K t)) (ne : ∀ t, (K t).Nonempty)
    (cover : ∀ x, ∃ t, x ∈ K t) (lo hi : F → C)
    (near : ∀ x a b, x ∈ K a → x ∈ K b →
      Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b) :
    ∀ a b, Relation.ReflTransGen (fun a b => ∃ f, (a=lo f ∧ b=hi f) ∨ (a=hi f ∧ b=lo f)) a b := by
  classical
  let R : C → C → Prop := fun a b => ∃ f, (a=lo f ∧ b=hi f) ∨ (a=hi f ∧ b=lo f)
  have walk (x : B) (a b : C) (p : Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b) :
      Relation.ReflTransGen R a b := by
    induction p with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail edge.2.2
  intro a b
  change Relation.ReflTransGen R a b
  by_contra miss
  let P : Set C := {c | Relation.ReflTransGen R a c}
  let U : Set B := ⋃ t : P, K t.val
  let W : Set B := ⋃ t : ↥(Pᶜ : Set C), K t.val
  have uC : IsClosed U := isClosed_iUnion_of_finite (fun t : P => closed t.val)
  have wC : IsClosed W := isClosed_iUnion_of_finite (fun t : ↥(Pᶜ : Set C) => closed t.val)
  have all : (univ : Set B) ⊆ U ∪ W := by
    intro x _
    obtain ⟨c,hc⟩ := cover x
    by_cases h : c ∈ P
    · exact Or.inl (mem_iUnion.mpr ⟨⟨c,h⟩,hc⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨c,h⟩,hc⟩)
  have left : ((univ : Set B) ∩ U).Nonempty := by
    obtain ⟨x,hx⟩ := ne a
    exact ⟨x,mem_univ _,mem_iUnion.mpr ⟨⟨a,Relation.ReflTransGen.refl⟩,hx⟩⟩
  have right : ((univ : Set B) ∩ W).Nonempty := by
    obtain ⟨x,hx⟩ := ne b
    exact ⟨x,mem_univ _,mem_iUnion.mpr ⟨⟨b,miss⟩,hx⟩⟩
  obtain ⟨x,_,hx,hy⟩ := (isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set B)))
    U W uC wC all left right
  obtain ⟨i,xi⟩ := mem_iUnion.mp hx
  obtain ⟨j,xj⟩ := mem_iUnion.mp hy
  have iPath : Relation.ReflTransGen R a i.val := i.property
  exact j.property (iPath.trans (walk x i.val j.val (near x i.val j.val xi xj)))

#print axioms actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface
#print axioms actual_spin_the_small_native_star_at_one_barycentric_point_has_exactly_its_own_closed_coface_incidence
#print axioms actual_spin_a_connected_physical_realization_with_connected_incident_links_has_one_global_face_adjacency_component
end
end EMClassification.Tod3.SpinObstruction