import C30RSeatSpin.OriginalPhysicalFiniteSingularSupportsDetectTheirOwnActualNeighborhoods
import C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisDetectsActualClassesOnTwoClosedSupports
import Mathlib.Topology.Compactness.LocallyCompact

/-! Detection of an actual relative class on a compact support from its
pointwise restrictions. The only missing payment in this abstract
comparison is the next-degree vanishing on compact supports. Once it
is given, true finite singular supports and the original relative
Mayer–Vietoris comparison produce one genuine bounding chain. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X]

theorem original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace
    {B D : Set X} (inc : B⊆D) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeCycle B n z) : originalActualRelativeDegreeCycle D n z :=
  original_chain_inside_mono inc hz

theorem original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
    {B D : Set X} (inc : B⊆D) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeNull B n z) : originalActualRelativeDegreeNull D n z := by
  obtain ⟨w,hw⟩:=hz
  exact ⟨w,original_chain_inside_mono inc hw⟩

theorem the_true_finite_union_of_actual_compact_supports_is_compact
    (F : Finset I) (C : I→Set X) (cc : ∀ i,IsCompact (C i)) : IsCompact (F.sup C) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact isCompact_empty
  | @insert i F hi ih =>
    rw [Finset.sup_insert]
    exact (cc i).union ih

theorem a_genuine_relative_cycle_bounding_on_every_member_of_a_finite_actual_compact_cover_bounds_on_the_same_union
    [T2Space X] (F : Finset I) (C : I→Set X) (cc : ∀ i,IsCompact (C i)) (n : ℕ)
    (higher : ∀ A : Set X,IsCompact A→OriginalActualRelativeDegreeAllBound Aᶜ (n+1))
    (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeCycle (F.sup C)ᶜ n z)
    (H : ∀i∈F,originalActualRelativeDegreeNull (C i)ᶜ n z) :
    originalActualRelativeDegreeNull (F.sup C)ᶜ n z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    simp only [Finset.sup_empty,bot_eq_empty,compl_empty,map_zero,add_zero]
    exact (original_support_in_actual_subspace_iff z).2 (fun _ _=>subset_univ _)
  | @insert i F hi ih =>
    let D := F.sup C
    have dc : IsCompact D := the_true_finite_union_of_actual_compact_supports_is_compact F C cc
    have C₁ : C i⊆(insert i F).sup C := Finset.le_sup (Finset.mem_insert_self _ _)
    have C₂ : D⊆(insert i F).sup C := by
      rw [Finset.sup_insert]
      exact le_sup_right
    have dj : originalActualRelativeDegreeCycle Dᶜ n z :=
      original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr C₂) n z hz
    have dn : originalActualRelativeDegreeNull Dᶜ n z :=
      ih dj (fun j hj=>H j (Finset.mem_insert_of_mem hj))
    have mh := higher (C i∩D) ((cc i).inter_right dc.isClosed)
    rw [compl_inter] at mh
    have union : (insert i F).sup C=C i∪D := by
      calc
        _=C i ⊔ F.sup C := Finset.sup_insert
        _=_ := by ext t; rfl
    have hs : originalActualRelativeDegreeCycle ((C i)ᶜ∩Dᶜ) n z := by
      rw [←compl_union,←union]
      exact hz
    have pays := a_true_relative_cycle_bounding_on_each_of_two_original_closed_supports_bounds_on_their_union_if_the_actual_higher_intersection_class_vanishes
      (C i)ᶜ Dᶜ (cc i).isClosed.isOpen_compl dc.isClosed.isOpen_compl n mh z hs
      (H i (Finset.mem_insert_self _ _)) dn
    rwa [←compl_union,←union] at pays

theorem a_true_relative_class_on_an_actual_compact_support_is_detected_by_all_its_same_pointwise_classes
    [T2Space X] [LocallyCompactSpace X] (A : Set X) (aC : IsCompact A) (n : ℕ)
    (higher : ∀ C : Set X,IsCompact C→OriginalActualRelativeDegreeAllBound Cᶜ (n+1))
    (z : NativeChain X (n+1)) (hz : originalActualRelativeDegreeCycle Aᶜ n z)
    (hp : ∀ x∈A,originalActualRelativeDegreeNull ({x}ᶜ : Set X) n z) :
    originalActualRelativeDegreeNull Aᶜ n z := by
  classical
  have patches (p : A) : ∃ C : Set X, IsCompact C ∧ p.val∈interior C ∧
      originalActualRelativeDegreeNull Cᶜ n z := by
    have sp : ({p.val}:Set X)⊆A := Set.singleton_subset_iff.mpr p.property
    have rel : originalActualRelativeDegreeCycle ({p.val}ᶜ : Set X) n z :=
      original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr sp) n z hz
    obtain ⟨U,uo,hU,_,uNull⟩:=one_actual_relative_class_that_bounds_off_an_original_support_already_bounds_off_one_true_open_neighborhood
      ({p.val}:Set X) n z rel (hp p.val p.property)
    obtain ⟨C,Cn,CU,Cc⟩:=local_compact_nhds (uo.mem_nhds (hU (mem_singleton p.val)))
    exact ⟨C,Cc,mem_interior_iff_mem_nhds.mpr Cn,
      original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr CU) n z uNull⟩
  choose P hP using patches
  let C (p : A) := P p∩A
  have cc (p : A) : IsCompact (C p) := (hP p).1.inter_right aC.isClosed
  have Acover : A⊆⋃ p : A,interior (P p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(hP ⟨x,hx⟩).2.1⟩
  obtain ⟨F,hF⟩:=aC.elim_finite_subcover (fun p : A=>interior (P p)) (fun _=>isOpen_interior) Acover
  have eq : F.sup C=A := by
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      exact Set.inter_subset_right
    · intro x hx
      obtain ⟨p,h⟩:=mem_iUnion.mp (hF hx)
      obtain ⟨kf,k⟩:=mem_iUnion.mp h
      have incl : C p⊆F.sup C := Finset.le_sup kf
      exact incl ⟨interior_subset k,hx⟩
  have zFeed : originalActualRelativeDegreeCycle (F.sup C)ᶜ n z := by rw [eq]; exact hz
  have hp' (p : A) (_ : p∈F) : originalActualRelativeDegreeNull (C p)ᶜ n z :=
    original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
      (compl_subset_compl.mpr Set.inter_subset_left) n z (hP p).2.2
  have out := a_genuine_relative_cycle_bounding_on_every_member_of_a_finite_actual_compact_cover_bounds_on_the_same_union F C cc n higher z zFeed hp'
  rwa [eq] at out

#print axioms a_genuine_relative_cycle_bounding_on_every_member_of_a_finite_actual_compact_cover_bounds_on_the_same_union
#print axioms a_true_relative_class_on_an_actual_compact_support_is_detected_by_all_its_same_pointwise_classes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
