import TOD4_S1_ACTUAL_TRUE_TIMELIKE_CROSSING_LOCATES_OLD_CUT_EVENT_R3
import TOD4_S1_ACTUAL_CLOSED_OLD_CUT_PHYSICAL_ENDPOINT_WRITES_RIM_SIDE
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Given the cooriented physical sides and their finite-piece
invariance, identify them with the literal relative chronological
past/future of the distinguished old cut. The reference is one
actual far T-orbit through that same cut, not an auxiliary clock. -/
theorem ClassificationInput.actualS1_distinguished_true_sides_read_as_original_chronology
    (H : ClassificationInput (M:=M) (S:=S)) (u : H.FarLabel)
    (P F : Set H.outside) (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F)
    (PC : Disjoint P (H.cutComponent (H.actualTailCut u).val))
    (FC : Disjoint F (H.cutComponent (H.actualTailCut u).val))
    (cover : P∪F∪H.cutComponent (H.actualTailCut u).val=univ)
    (future : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→x∈F→y∈F)
    (past : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→y∈P→x∈P) :
    let C := H.cutComponent (H.actualTailCut u).val
    P={p | ∃ z : C, Chronological H.g H.timeDirection p.val z.val.val} ∧
    F={p | ∃ z : C, Chronological H.g H.timeDirection z.val.val p.val} := by
  intro C
  let a := (H.actualTailCut u).val
  let j := H.selectedEnd.ι u.val
  have jE : j∈endTail H.selectedEnd.ι H.R := ⟨u.val,u.property,rfl⟩
  let e := H.originalTailStationaryLine j jE
  have e0 : e 0=a := rfl
  have aC : a∈C := mem_connectedComponentIn (H.actualTailCut u).property
  have line {s t : ℝ} (S : s<t) :
      Chronological H.g H.timeDirection (e s).val (e t).val :=
    actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator j (H.futureGeneratorOnOriginalTailOrbit jE) S
  have noCut (x y : H.outside) (X : x∈C) (Y : y∈C) :
      ¬ Chronological H.g H.timeDirection x.val y.val :=
    H.actualCut_noChronology (connectedComponentIn_subset H.cutInExterior a X)
      (connectedComponentIn_subset H.cutInExterior a Y)
  have side (p : H.outside) : p∈P∨p∈F∨p∈C := by
    have J : p∈P∪F∪C := by rw [cover]; exact mem_univ _
    rcases J with (J|J)|J
    · exact Or.inl J
    · exact Or.inr (Or.inl J)
    · exact Or.inr (Or.inr J)
  have upper (t : ℝ) (t0 : 0<t) : e t∈F := by
    have B := line t0
    rw [e0] at B
    rcases side (e t) with P'|F'|C'
    · exact (Set.disjoint_left.mp PC (past a (e t) B P') aC).elim
    · exact F'
    · exact (noCut a (e t) aC C' B).elim
  have lower (t : ℝ) (t0 : t<0) : e t∈P := by
    have B := line t0
    rw [e0] at B
    rcases side (e t) with P'|F'|C'
    · exact P'
    · exact (Set.disjoint_left.mp FC (future (e t) a B F') aC).elim
    · exact (noCut (e t) a C' aC B).elim
  have bracket (p : H.outside) : ∃ s t : ℝ,s<0 ∧ 0<t ∧
      Chronological H.g H.timeDirection (e s).val p.val ∧
      Chronological H.g H.timeDirection p.val (e t).val := by
    obtain ⟨s,t,B⟩ := H.actualFixedEndCompactBracket u.val u.property {p} isCompact_singleton
    obtain ⟨L,R⟩ := B p (mem_singleton _)
    let s' := min s 0-1
    let t' := max t 0+1
    have hs : s'<s := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
    have ht : t<t' := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hs0 : s'<0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
    have ht0 : 0<t' := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact ⟨s',t',hs0,ht0,(line hs).trans L,R.trans (line ht)⟩
  constructor
  · ext p; constructor
    · intro X
      obtain ⟨_,t,_,t0,_,B⟩ := bracket p
      obtain ⟨z,L,_⟩ := H.actualS1_original_chronology_crosses_same_cut
        a P F Po Fo PF PC FC cover p (e t) X (upper t t0) B
      exact ⟨z,L⟩
    · rintro ⟨z,L⟩
      exact (H.actualS1_original_timelike_rim_reads_closed_cut_side a P F PC FC cover
        future past z.val.val (subset_closure ⟨z.val,z.property,rfl⟩) p).1 L
  · ext p; constructor
    · intro X
      obtain ⟨s,_,s0,_,B,_⟩ := bracket p
      obtain ⟨z,_,R⟩ := H.actualS1_original_chronology_crosses_same_cut
        a P F Po Fo PF PC FC cover (e s) p (lower s s0) X B
      exact ⟨z,R⟩
    · rintro ⟨z,R⟩
      exact (H.actualS1_original_timelike_rim_reads_closed_cut_side a P F PC FC cover
        future past z.val.val (subset_closure ⟨z.val,z.property,rfl⟩) p).2 R

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_true_sides_read_as_original_chronology