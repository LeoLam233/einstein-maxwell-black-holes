import C30RSeatSpin.OriginalPhysicalAFiniteNativeWireTreeHasItsOwnSeparatingCutsAndArbitrarySignedEdgeDifferences
import Mathlib.Analysis.Normed.Field.Basic

/-! A nonempty subfamily of a genuine dual tree has a leaf. Retaining
only incident faces, signed edge charges are freely prescribed on the
wires by the same separating cuts. A nonzero constant null mode gives
strictly fewer wires than incident faces, so not every valence can be
at least two. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {E F : Type*} [DecidableEq E] [Fintype F]

theorem every_nonempty_native_wire_forest_has_an_actual_incident_vertex_touched_by_exactly_one_of_its_own_wires
    (c d : E→F) (U : Finset E) (live : U.Nonempty)
    (different : ∀ e∈U,c e≠d e)
    (cuts : ∀ e∈U,¬originalSelectedNativeWalk c d (U.erase e) (c e) (d e)) :
    ∃ f : F,∃ e∈U,(c e=f∨d e=f) ∧ ∀ j∈U,(c j=f∨d j=f)→j=e := by
  classical
  let W := ↥U
  let Faces := {f : F // ∃ e∈U,c e=f∨d e=f}
  let C0 (e : W) : Faces := ⟨c e.val,e.val,e.property,Or.inl rfl⟩
  let D0 (e : W) : Faces := ⟨d e.val,e.val,e.property,Or.inr rfl⟩
  letI : Fintype W := inferInstance
  letI : Fintype Faces := inferInstance
  have liftedCuts (e : W) (_ : e∈(Finset.univ : Finset W)) :
      ¬originalSelectedNativeWalk C0 D0 ((Finset.univ : Finset W).erase e) (C0 e) (D0 e) := by
    intro loop
    have convert (x y : Faces)
        (h : originalSelectedNativeWalk C0 D0 ((Finset.univ : Finset W).erase e) x y) :
        originalSelectedNativeWalk c d (U.erase e.val) x.val y.val := by
      induction h with
      | rel x y h =>
        obtain ⟨j,jw,ex,ey⟩ := h
        have js := Finset.mem_erase.mp jw
        exact Relation.EqvGen.rel _ _ ⟨j.val,Finset.mem_erase.mpr ⟨fun eq=>js.1 (Subtype.ext eq),j.property⟩,
          congrArg Subtype.val ex,congrArg Subtype.val ey⟩
      | refl x => exact Relation.EqvGen.refl _
      | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
      | trans _ _ _ _ _ h k => exact Relation.EqvGen.trans _ _ _ h k
    exact cuts e.val e.property (convert _ _ loop)
  let A := nativeFiniteAngularVertexCoboundary (K:=ℝ) C0 D0
  have onto : Surjective A := by
    intro s
    let r (e : ↥(Finset.univ : Finset W)) := s e.val
    obtain ⟨h,hh⟩ := every_native_wire_with_a_separating_cut_has_its_own_independent_signed_edge_difference
      C0 D0 Finset.univ liftedCuts r
    exact ⟨h,funext (fun e=>hh ⟨e,Finset.mem_univ e⟩)⟩
  obtain ⟨e₀,he₀⟩ := live
  let f₀ : Faces := C0 ⟨e₀,he₀⟩
  let one : A.ker := ⟨fun _=>1,LinearMap.mem_ker.mpr (by
    funext e
    change (1:ℝ)-1=0
    exact sub_self _)⟩
  have oneNe : one≠0 := by
    intro h
    have eq : (one.val f₀ : ℝ)=((0:A.ker).val f₀) := congrArg (fun g : A.ker=>g.val f₀) h
    exact one_ne_zero eq
  letI : Nontrivial A.ker := ⟨⟨one,0,oneNe⟩⟩
  have kerPos : 0<Module.finrank ℝ A.ker := Module.finrank_pos
  have rank := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at rank
  have more : Fintype.card W<Fintype.card Faces := by omega
  let incidence (f : Faces) := Finset.univ.filter (fun e : W=>C0 e=f∨D0 e=f)
  have count : (∑ f : Faces,(incidence f).card)=2*Fintype.card W := by
    calc
      _=∑ f : Faces,∑ e : W,if C0 e=f∨D0 e=f then 1 else 0 := by
        simp only [incidence,Finset.card_eq_sum_ones,Finset.sum_filter]
      _=∑ e : W,∑ f : Faces,if C0 e=f∨D0 e=f then 1 else 0 := Finset.sum_comm
      _=∑ _ : W,2 := by
        apply Finset.sum_congr rfl
        intro e _
        have equal : (Finset.univ.filter (fun f : Faces=>C0 e=f∨D0 e=f))={C0 e,D0 e} := by
          ext f
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
          exact or_congr eq_comm eq_comm
        have ne : C0 e≠D0 e := fun q=>different e.val e.property (congrArg Subtype.val q)
        rw [← Finset.sum_filter,equal]
        simp [ne]
      _=_ := by simp [Nat.mul_comm]
  by_contra nob
  have degree (f : Faces) : 2≤(incidence f).card := by
    obtain ⟨e,eu,hit⟩ := f.property
    let i : W := ⟨e,eu⟩
    have iHit : C0 i=f∨D0 i=f := hit.elim (fun x=>Or.inl (Subtype.ext x)) (fun x=>Or.inr (Subtype.ext x))
    have another : ∃ j∈U,(c j=f.val∨d j=f.val)∧j≠e := by
      by_contra no
      apply nob
      refine ⟨f.val,e,eu,hit,?_⟩
      intro j hu h
      by_contra ne
      exact no ⟨j,hu,h,ne⟩
    obtain ⟨j,ju,jhit,jne⟩ := another
    let j0 : W := ⟨j,ju⟩
    have jHit : C0 j0=f∨D0 j0=f := jhit.elim (fun x=>Or.inl (Subtype.ext x)) (fun x=>Or.inr (Subtype.ext x))
    have ne : i≠j0 := fun h=>jne (congrArg Subtype.val h).symm
    have sub : ({i,j0}:Finset W)⊆incidence f := by
      intro q hu
      rcases Finset.mem_insert.mp hu with h|h
      · subst q
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,iHit⟩
      · have eq := Finset.mem_singleton.mp h
        subst q
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,jHit⟩
    simpa [ne] using Finset.card_le_card sub
  have impossible : (∑ _ : Faces,2)≤∑ f : Faces,(incidence f).card :=
    Finset.sum_le_sum (fun f _=>degree f)
  have hits : (∑ _ : Faces,(2:ℕ))=2*Fintype.card Faces := by simp [Nat.mul_comm]
  rw [hits,count] at impossible
  omega

#print axioms every_nonempty_native_wire_forest_has_an_actual_incident_vertex_touched_by_exactly_one_of_its_own_wires
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
