import C30RSeatSpin.OriginalPhysicalActualRelativeFillersGlueWithBothPrescribedLocalGermsR2
import C30RSeatSpin.OriginalPhysicalFiniteCompactSupportsGlueOneGenuineGlobalOrientationClass

/-! Finite assembly of the genuine compatible three-chain fillers on the
same compact support. Pointwise matching is promoted to matching
on the full actual intersections of the chosen compact pieces, before
the next Mayer–Vietoris gluing, on the original singular carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X]

private theorem actualCompactFillDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀ a : ZMod 2,a+a=0 by decide) _

private theorem actualCompactFillCancelMiddle {n : ℕ} (z w x : NativeChain X n) :
    (z+w)+(w+x)=z+x := by
  calc
    _=(w+w)+(z+x) := by ac_rfl
    _=_ := by rw [actualCompactFillDoubleZero,zero_add]

private theorem actualCompactFillPointInFinsetSup (F : Finset I) (C : I→Set X) (x : X) :
    x∈F.sup C ↔ ∃i∈F,x∈C i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sup_insert]
    change (x∈C i ∨ x∈F.sup C) ↔ _
    rw [ih]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨i,Finset.mem_insert_self _ _,h⟩
      · exact ⟨j,Finset.mem_insert_of_mem hj,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Finset.mem_insert.mp hj with e|hj
      · subst j
        exact Or.inl h
      · exact Or.inr ⟨j,hj,h⟩

private theorem actualCompactFillRestrict
    {A : Set X} {x : X} (hx : x∈A) (u : NativeChain X 3)
    (hu : originalActualRelativeDegreeNull Aᶜ 2 u) :
    originalActualRelativeDegreeNull ({x}ᶜ : Set X) 2 u :=
  original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) 2 u hu

theorem prescribed_compatible_relative_fillers_on_finitely_many_actual_compact_pieces_assemble_one_unchanged_relative_second_filling
    [T2Space X] [LocallyCompactSpace X]
    (higher : ∀ A : Set X,IsCompact A→OriginalActualRelativeDegreeAllBound Aᶜ 3)
    (C : I→Set X) (cc : ∀i,IsCompact (C i)) (F : Finset I)
    (z : NativeChain X 2) (zc : originalActualRelativeDegreeCycle (F.sup C)ᶜ 1 z)
    (g : I→NativeChain X 3)
    (paid : ∀i∈F,z+originalStandardDegreeBoundary X 2 (g i)∈originalChainIn (C i)ᶜ 2)
    (agrees : ∀i∈F,∀j∈F,∀x∈C i, x∈C j→
      originalActualRelativeDegreeNull ({x}ᶜ : Set X) 2 (g i+g j)) :
    ∃ u : NativeChain X 3,
      (z+originalStandardDegreeBoundary X 2 u∈originalChainIn (F.sup C)ᶜ 2) ∧
      ∀i∈F,∀x∈C i,originalActualRelativeDegreeNull ({x}ᶜ : Set X) 2 (u+g i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,?_⟩
    · change z+originalStandardDegreeBoundary X 2 0∈_
      rw [map_zero,add_zero,Finset.sup_empty,Set.bot_eq_empty,Set.compl_empty]
      apply (the_true_finite_singular_support_is_the_exact_reader_of_its_original_subspace z univ).2
      exact subset_univ _
    · simp
  | @insert i T ni ih =>
    let D := T.sup C
    let A := C i
    have Dc : IsCompact D := the_true_finite_union_of_actual_compact_supports_is_compact T C cc
    have Ac : IsCompact A := cc i
    have union : (insert i T).sup C=A∪D := by
      rw [Finset.sup_insert]
      rfl
    have hzD : originalActualRelativeDegreeCycle Dᶜ 1 z :=
      original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace
        (compl_subset_compl.mpr (show D⊆(insert i T).sup C by rw [union]; exact subset_union_right)) 1 z zc
    obtain ⟨v,hv,Vag⟩:=ih hzD
      (fun j hj=>paid j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk=>agrees j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hu := paid i (Finset.mem_insert_self i T)
    have Gc : originalActualRelativeDegreeCycle (A∩D)ᶜ 2 (g i+v) := by
      let d := originalStandardDegreeBoundary X 2
      have ab := (originalChainIn (A∩D)ᶜ 2).add_mem
        (original_chain_inside_mono (compl_subset_compl.mpr inter_subset_left) hu)
        (original_chain_inside_mono (compl_subset_compl.mpr inter_subset_right) hv)
      change (z+d (g i))+(z+d v)∈_ at ab
      have expr : (z+d (g i))+(z+d v)=d (g i+v) := by
        rw [map_add]
        calc
          _=(z+z)+(d (g i)+d v) := by ac_rfl
          _=_ := by rw [actualCompactFillDoubleZero,zero_add]
      rwa [expr] at ab
    have Gpoints (x : X) (hx : x∈A∩D) :
        originalActualRelativeDegreeNull ({x}ᶜ : Set X) 2 (g i+v) := by
      obtain ⟨j,jT,hj⟩:=(actualCompactFillPointInFinsetSup T C x).1 hx.2
      have a := agrees i (Finset.mem_insert_self i T) j (Finset.mem_insert_of_mem jT) x hx.1 hj
      have b := Vag j jT x hj
      have e := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set ({x}ᶜ : Set X) 2 _ _ a b
      rw [add_comm v (g j),actualCompactFillCancelMiddle] at e
      exact e
    have Gnull : originalActualRelativeDegreeNull (A∩D)ᶜ 2 (g i+v) :=
      a_true_relative_class_on_an_actual_compact_support_is_detected_by_all_its_same_pointwise_classes
        (A∩D) (Ac.inter_right Dc.isClosed) 2 higher (g i+v) Gc Gpoints
    rw [compl_inter] at Gnull
    rw [union,compl_union] at zc ⊢
    obtain ⟨u,hfull,matchA,matchD⟩:=
      two_genuine_relative_fillers_whose_difference_bounds_on_their_actual_overlap_join_to_one_filler_with_both_of_their_original_germs
        Aᶜ Dᶜ Ac.isClosed.isOpen_compl Dc.isClosed.isOpen_compl 1 z zc (g i) v hu hv Gnull
    refine ⟨u,hfull,?_⟩
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with e|jt
    · subst j
      exact actualCompactFillRestrict hx (u+g i) matchA
    · have hD : x∈D := (actualCompactFillPointInFinsetSup T C x).2 ⟨j,jt,hx⟩
      have first := actualCompactFillRestrict hD (u+v) matchD
      have second := Vag j jt x hx
      have h := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set ({x}ᶜ : Set X) 2 _ _ first second
      rwa [actualCompactFillCancelMiddle] at h

theorem a_genuine_relative_second_cycle_with_matching_actual_open_fillers_bounds_on_the_same_original_compact_support
    [T2Space X] [LocallyCompactSpace X]
    (A : Set X) (Ac : IsCompact A)
    (higher : ∀ D : Set X,IsCompact D→OriginalActualRelativeDegreeAllBound Dᶜ 3)
    (z : NativeChain X 2) (zc : originalActualRelativeDegreeCycle Aᶜ 1 z)
    (V : A→Set X) (g : A→NativeChain X 3)
    (pay : ∀i,IsOpen (V i) ∧ i.val∈V i ∧
      z+originalStandardDegreeBoundary X 2 (g i)∈originalChainIn (V i)ᶜ 2)
    (agrees : ∀i j p : A,p.val∈V i→p.val∈V j→
      originalActualRelativeDegreeNull ({p.val}ᶜ : Set X) 2 (g i+g j)) :
    originalActualRelativeDegreeNull Aᶜ 1 z := by
  classical
  have one (i : A) : ∃ C : Set X,IsCompact C ∧ i.val∈interior C ∧ C⊆V i := by
    obtain ⟨P,Pn,PV,Pc⟩:=local_compact_nhds ((pay i).1.mem_nhds (pay i).2.1)
    exact ⟨P,Pc,mem_interior_iff_mem_nhds.mpr Pn,PV⟩
  choose P p using one
  let C (i : A) := P i∩A
  have cc (i : A) : IsCompact (C i) := (p i).1.inter_right Ac.isClosed
  have cover : A⊆⋃i:A,interior (P i) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(p ⟨x,hx⟩).2.1⟩
  obtain ⟨F,hF⟩:=Ac.elim_finite_subcover (fun i : A=>interior (P i)) (fun _=>isOpen_interior) cover
  have cf : F.sup C=A := by
    ext x
    rw [actualCompactFillPointInFinsetSup]
    constructor
    · rintro ⟨i,_,hx⟩
      exact hx.2
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hF hx)
      obtain ⟨fi,ix⟩:=mem_iUnion.mp hi
      exact ⟨i,fi,interior_subset ix,hx⟩
  have z' : originalActualRelativeDegreeCycle (F.sup C)ᶜ 1 z := by rwa [cf]
  have pay' (i : A) (_ : i∈F) :
      z+originalStandardDegreeBoundary X 2 (g i)∈originalChainIn (C i)ᶜ 2 :=
    original_chain_inside_mono (compl_subset_compl.mpr (show C i⊆V i from fun _ h=>(p i).2.2 h.1)) (pay i).2.2
  have agreeOn (i : A) (_ : i∈F) (j : A) (_ : j∈F) (x : X) (xi : x∈C i) (xj : x∈C j) :
      originalActualRelativeDegreeNull ({x}ᶜ : Set X) 2 (g i+g j) :=
    agrees i j ⟨x,xi.2⟩ ((p i).2.2 xi.1) ((p j).2.2 xj.1)
  obtain ⟨u,uf,_⟩:=
    prescribed_compatible_relative_fillers_on_finitely_many_actual_compact_pieces_assemble_one_unchanged_relative_second_filling
      higher C cc F z z' g pay' agreeOn
  rw [cf] at uf
  exact ⟨u,uf⟩

#print axioms prescribed_compatible_relative_fillers_on_finitely_many_actual_compact_pieces_assemble_one_unchanged_relative_second_filling
#print axioms a_genuine_relative_second_cycle_with_matching_actual_open_fillers_bounds_on_the_same_original_compact_support
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
