import TOD4_S1_ACTUAL_OLD_CUT_NATIVE_CONNECTED_SIDES_R4
import DOC_CAUSAL_RESTRICTION_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- An original timelike piece from opposite open sides contains a
true same-cut event at an interior parameter, so its two strict
links use that very piece rather than a reselected curve. -/
theorem ClassificationInput.actualS1_original_timelike_piece_crosses_same_cut
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P F : Set H.outside) (Po : IsOpen P) (Fo : IsOpen F)
    (PF : Disjoint P F) (PC : Disjoint P (H.cutComponent a))
    (FC : Disjoint F (H.cutComponent a)) (all : P∪F∪H.cutComponent a=univ)
    (p q : H.outside) (pP : p∈P) (qF : q∈F)
    (T : TimelikePiece H.g H.timeDirection p.val q.val) :
    ∃ z : H.cutComponent a,
      Chronological H.g H.timeDirection p.val z.val.val ∧
      Chronological H.g H.timeDirection z.val.val q.val := by
  classical
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  obtain ⟨c,c0,c1,cC,cV⟩ := T
  have left (t : ℝ) (t0 : 0<t) (t1 : t≤1) :
      Chronological H.g H.timeDirection p.val (c t) := by
    have J := timelikePiece_positiveAffineCut H.g H.timeDirection c
      (a:=0) (b:=t) le_rfl t0 t1 cC cV
    rw [c0] at J
    exact Relation.TransGen.single J
  have right (t : ℝ) (t0 : 0≤t) (t1 : t<1) :
      Chronological H.g H.timeDirection (c t) q.val := by
    have J := timelikePiece_positiveAffineCut H.g H.timeDirection c
      (a:=t) (b:=1) t0 t1 le_rfl cC cV
    rw [c1] at J
    exact Relation.TransGen.single J
  let I : Set ℝ := Icc 0 1
  have D (t : I) : c t.val∈H.outside := by
    by_cases h0 : t.val=0
    · rw [h0,c0]; exact p.property
    by_cases h1 : t.val=1
    · rw [h1,c1]; exact q.property
    exact chronoPastFuture_mem_of_between H.g H.timeDirection A p.property q.property
      (left t.val (lt_of_le_of_ne t.property.1 (Ne.symm h0)) t.property.2)
      (right t.val t.property.1 (lt_of_le_of_ne t.property.2 h1))
  let e : I→H.outside := fun t=>⟨c t.val,D t⟩
  have eC : Continuous e := (continuousOn_iff_continuous_domRestrict.mp cC).subtype_mk _
  have B : IsPreconnected (range e) := by
    let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    rw [←image_univ]
    exact isPreconnected_univ.image e eC.continuousOn
  let A0 : I := ⟨0,le_rfl,zero_le_one⟩
  let A1 : I := ⟨1,zero_le_one,le_rfl⟩
  have e0 : e A0=p := Subtype.ext c0
  have e1 : e A1=q := Subtype.ext c1
  have exists' : ∃ t : I,e t∈H.cutComponent a := by
    by_contra! none
    have incl : range e⊆P∪F := by
      rintro _ ⟨t,rfl⟩
      have h : e t∈P∪F∪H.cutComponent a := by rw [all]; exact mem_univ _
      exact h.resolve_right (none t)
    obtain ⟨z,_,zp,zf⟩ := B P F Po Fo incl
      ⟨p,⟨A0,e0⟩,pP⟩ ⟨q,⟨A1,e1⟩,qF⟩
    exact (Set.disjoint_left.mp PF zp zf)
  obtain ⟨t,T⟩ := exists'
  have t0 : 0<t.val := lt_of_le_of_ne t.property.1 (fun E=>by
    have E' : t=A0 := Subtype.ext E.symm
    rw [E',e0] at T
    exact Set.disjoint_left.mp PC pP T)
  have t1 : t.val<1 := lt_of_le_of_ne t.property.2 (fun E=>by
    have E' : t=A1 := Subtype.ext E
    rw [E',e1] at T
    exact Set.disjoint_left.mp FC qF T)
  exact ⟨⟨e t,T⟩,left t.val t0 t.property.2,right t.val t.property.1 t1⟩

/-- A finite actual chronological word with endpoints on opposite
sides has the same true cut point between them, even at joins. -/
theorem ClassificationInput.actualS1_original_chronology_crosses_same_cut
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P F : Set H.outside) (Po : IsOpen P) (Fo : IsOpen F)
    (PF : Disjoint P F) (PC : Disjoint P (H.cutComponent a))
    (FC : Disjoint F (H.cutComponent a)) (all : P∪F∪H.cutComponent a=univ)
    (p q : H.outside) (pP : p∈P) (qF : q∈F)
    (T : Chronological H.g H.timeDirection p.val q.val) :
    ∃ z : H.cutComponent a,
      Chronological H.g H.timeDirection p.val z.val.val ∧
      Chronological H.g H.timeDirection z.val.val q.val := by
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  have go (y : M) (R : Relation.TransGen (TimelikePiece H.g H.timeDirection) p.val y) :
      ∀ (Y : y∈H.outside), (⟨y,Y⟩ : H.outside)∈F→
        ∃ z : H.cutComponent a,
          Chronological H.g H.timeDirection p.val z.val.val ∧
          Chronological H.g H.timeDirection z.val.val y := by
    induction R with
    | single W =>
      intro Y YF
      exact H.actualS1_original_timelike_piece_crosses_same_cut a P F Po Fo PF PC FC all p ⟨_,Y⟩ pP YF W
    | @tail m y V W ih =>
      intro Y YF
      have W' : Chronological H.g H.timeDirection m y := Relation.TransGen.single W
      have MD : m∈H.outside := chronoPastFuture_mem_of_between H.g H.timeDirection A p.property Y V W'
      let x : H.outside := ⟨m,MD⟩
      have cov : x∈P∪F∪H.cutComponent a := by rw [all]; exact mem_univ _
      rcases cov with (xP|xF)|xC
      · obtain ⟨z,L,R⟩ :=
          H.actualS1_original_timelike_piece_crosses_same_cut a P F Po Fo PF PC FC all x ⟨_,Y⟩ xP YF W
        exact ⟨z,V.trans L,R⟩
      · obtain ⟨z,L,R⟩ := ih MD xF
        exact ⟨z,L,R.trans W'⟩
      · exact ⟨⟨x,xC⟩,V,W'⟩
  exact go q.val T q.property qF

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_timelike_piece_crosses_same_cut
#print axioms EMClassification.ClassificationInput.actualS1_original_chronology_crosses_same_cut