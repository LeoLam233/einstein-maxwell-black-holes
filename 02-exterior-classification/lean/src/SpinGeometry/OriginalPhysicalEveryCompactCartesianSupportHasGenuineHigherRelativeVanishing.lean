import C30RSeatSpin.OriginalPhysicalBoundedConvexChartSupportsHaveTheirOwnActualHigherRelativeVanishing
import C30RSeatSpin.OriginalPhysicalPointwiseRelativeClassesDetectTheirSameCompactSupportedClass

/-! Above degree three all actual relative classes of Euclidean space
on an arbitrary compact support vanish. A real finite chain's genuine
boundary avoids one open neighborhood of the support; finitely many
closed convex model balls inside that very neighborhood suffice. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X]

def OriginalHigherRelativeSupportsVanishInThreeDimensions (A : Set X) : Prop :=
  ∀ n : ℕ, OriginalActualRelativeDegreeAllBound Aᶜ (n+3)

theorem the_actual_empty_support_has_no_higher_relative_classes :
    OriginalHigherRelativeSupportsVanishInThreeDimensions (∅ : Set X) := by
  intro n z hz
  refine ⟨0,?_⟩
  simp only [compl_empty,map_zero,add_zero]
  exact (original_support_in_actual_subspace_iff z).2 (fun _ _=>subset_univ _)

theorem the_actual_union_of_two_compact_supports_has_higher_vanishing_if_both_and_their_true_intersection_do
    [T2Space X] (A B : Set X) (aC : IsCompact A) (bC : IsCompact B)
    (a : OriginalHigherRelativeSupportsVanishInThreeDimensions A)
    (b : OriginalHigherRelativeSupportsVanishInThreeDimensions B)
    (i : OriginalHigherRelativeSupportsVanishInThreeDimensions (A∩B)) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions (A∪B) := by
  intro n
  rw [compl_union]
  have h := i (n+1)
  rw [compl_inter] at h
  have eq : n+1+3=n+3+1 := by omega
  rw [eq] at h
  exact higher_vanishing_of_two_actual_closed_supports_and_their_true_intersection_pays_higher_vanishing_on_their_union
    Aᶜ Bᶜ aC.isClosed.isOpen_compl bC.isClosed.isOpen_compl (n+3) (a n) (b n) h

theorem an_actual_nonempty_compact_convex_support_has_its_higher_relative_vanishing_in_its_own_cartesian_model
    (A : Set SpaceModel) (ac : IsCompact A) (c : Convex ℝ A) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions A := by
  by_cases h : A.Nonempty
  · obtain ⟨p,hp⟩:=h
    obtain ⟨R,Rp,inc⟩:=ac.isBounded.subset_ball_lt 0 p
    exact the_original_cartesian_pair_has_no_genuine_relative_classes_above_three_on_any_true_bounded_convex_support A c p hp R Rp inc
  · have e : A=∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [e]
    exact the_actual_empty_support_has_no_higher_relative_classes

private theorem membership_in_an_actual_finite_sup_of_sets
    (F : Finset I) (C : I→Set X) (x : X) : x∈F.sup C ↔ ∃i∈F,x∈C i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty,bot_eq_empty,Set.mem_empty_iff_false,Finset.notMem_empty, false_and,exists_false]
  | @insert i F hi ih =>
    rw [Finset.sup_insert]
    change (x∈C i ∨ x∈F.sup C) ↔ _
    rw [ih]
    constructor
    · rintro (h|⟨j,hj,k⟩)
      · exact ⟨i,Finset.mem_insert_self _ _,h⟩
      · exact ⟨j,Finset.mem_insert_of_mem hj,k⟩
    · rintro ⟨j,hj,k⟩
      rcases Finset.mem_insert.mp hj with h|h
      · subst j
        exact Or.inl k
      · exact Or.inr ⟨j,h,k⟩

theorem higher_vanishing_of_actual_compact_supports_closed_under_compact_intersections_pays_their_true_finite_union
    [T2Space X] (P : Set X→Prop)
    (inter : ∀ A B : Set X,IsCompact A→IsCompact B→P A→P B→P (A∩B))
    (one : ∀ A : Set X,IsCompact A→P A→OriginalHigherRelativeSupportsVanishInThreeDimensions A)
    (F : Finset I) (C : I→Set X) (cc : ∀i,IsCompact (C i)) (pc : ∀i,P (C i)) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions (F.sup C) := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.sup_empty]
    exact the_actual_empty_support_has_no_higher_relative_classes
  | @insert i F hi ih =>
    let D := F.sup C
    let K (j : I) := C i∩C j
    have dc : IsCompact D := the_true_finite_union_of_actual_compact_supports_is_compact F C cc
    have kc (j : I) : IsCompact (K j) := (cc i).inter_right (cc j).isClosed
    have kp (j : I) : P (K j) := inter (C i) (C j) (cc i) (cc j) (pc i) (pc j)
    have shows : F.sup K=C i∩D := by
      ext x
      rw [membership_in_an_actual_finite_sup_of_sets]
      constructor
      · rintro ⟨j,hj,xj⟩
        exact ⟨xj.1,(membership_in_an_actual_finite_sup_of_sets F C x).2 ⟨j,hj,xj.2⟩⟩
      · rintro ⟨xi,h⟩
        obtain ⟨j,hj,xj⟩:=(membership_in_an_actual_finite_sup_of_sets F C x).1 h
        exact ⟨j,hj,xi,xj⟩
    have iv := ih K kc kp
    rw [shows] at iv
    have eu : (insert i F).sup C=C i∪D := by
      calc
        _=C i ⊔ F.sup C := Finset.sup_insert
        _=_ := by ext x; rfl
    rw [eu]
    exact the_actual_union_of_two_compact_supports_has_higher_vanishing_if_both_and_their_true_intersection_do
      (C i) D (cc i) dc (one (C i) (cc i) (pc i)) (ih C cc pc) iv

theorem a_true_finite_union_of_actual_compact_convex_cartesian_supports_has_higher_relative_vanishing
    (F : Finset I) (C : I→Set SpaceModel) (cc : ∀i,IsCompact (C i)) (cv : ∀i,Convex ℝ (C i)) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions (F.sup C) := by
  exact higher_vanishing_of_actual_compact_supports_closed_under_compact_intersections_pays_their_true_finite_union
    (fun A : Set SpaceModel=>Convex ℝ A)
    (fun _ _ _ _ a b=>a.inter b)
    an_actual_nonempty_compact_convex_support_has_its_higher_relative_vanishing_in_its_own_cartesian_model
    F C cc cv

theorem the_same_actual_cartesian_space_has_higher_relative_vanishing_on_every_one_of_its_real_compact_supports
    (A : Set SpaceModel) (ac : IsCompact A) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions A := by
  intro n z hz
  obtain ⟨U,Uo,AU,avoids⟩:=one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support _ A hz
  classical
  have get (p : A) : ∃ r>0,Metric.ball p.val r⊆U :=
    Metric.mem_nhds_iff.mp (Uo.mem_nhds (AU p.property))
  choose r rp enclosed using get
  let B (p : A) := Metric.closedBall p.val (r p/2)
  have Bc (p : A) : IsCompact (B p) := isCompact_closedBall _ _
  have Bv (p : A) : Convex ℝ (B p) := convex_closedBall _ _
  have BU (p : A) : B p⊆U := (closedBall_subset_ball (half_lt_self (rp p))).trans (enclosed p)
  have cover : A⊆⋃ p : A,Metric.ball p.val (r p/2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (rp ⟨x,hx⟩))⟩
  obtain ⟨F,hF⟩:=ac.elim_finite_subcover (fun p : A=>Metric.ball p.val (r p/2))
    (fun _=>Metric.isOpen_ball) cover
  let D := F.sup B
  have dU : D⊆U := Finset.sup_le (fun p _=>BU p)
  have ad : A⊆D := by
    intro x hx
    obtain ⟨p,h⟩:=mem_iUnion.mp (hF hx)
    obtain ⟨f,xb⟩:=mem_iUnion.mp h
    exact (membership_in_an_actual_finite_sup_of_sets F B x).2 ⟨p,f,ball_subset_closedBall xb⟩
  have dz : originalActualRelativeDegreeCycle Dᶜ (n+3) z :=
    original_chain_inside_mono (compl_subset_compl.mpr dU) avoids
  have res := a_true_finite_union_of_actual_compact_convex_cartesian_supports_has_higher_relative_vanishing F B Bc Bv n z dz
  exact original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr ad) (n+3) z res

#print axioms the_actual_union_of_two_compact_supports_has_higher_vanishing_if_both_and_their_true_intersection_do
#print axioms the_same_actual_cartesian_space_has_higher_relative_vanishing_on_every_one_of_its_real_compact_supports
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
