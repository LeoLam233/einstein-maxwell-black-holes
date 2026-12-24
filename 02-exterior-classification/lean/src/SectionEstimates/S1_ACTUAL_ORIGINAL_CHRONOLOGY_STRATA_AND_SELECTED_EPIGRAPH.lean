import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_SIGNED_KEEPS_FUTURE_COLUMN_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_LABELS_INHERIT_AND_TURN_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Exact membership in the two original open chronological sets
recovers the original interior, ordinary two sheets, and double
corner respectively on the actual exterior closure. -/
theorem ClassificationInput.actualS1_original_chronology_exact_strata_on_exterior_closure
    (H : ClassificationInput (M:=M) (S:=S)) {x : M} (X : x∈closure H.outside) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    let F := chronoFuture H.g H.timeDirection H.saturatedEnd
    (x∈H.outside ↔ x∈P ∧ x∈F) ∧
    (x∈H.Hminus ↔ x∈P ∧ x∉F) ∧
    (x∈H.Hplus ↔ x∉P ∧ x∈F) ∧
    (x∈H.HplusClosed ∩ H.HminusClosed ↔ x∉P ∧ x∉F) := by
  intro P F
  have po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨z,Z,Y⟩
    have U := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (U.mem_nhds Y) (fun _ Q=>⟨z,Z,Q⟩)
  have fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨z,Z,Y⟩
    have U := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (U.mem_nhds Y) (fun _ Q=>⟨z,Z,Q⟩)
  have eq : H.outside=P∩F := rfl
  have p : x∈closure P := closure_mono (fun z Z=>(show z∈P∩F from eq ▸ Z).1) X
  have f : x∈closure F := closure_mono (fun z Z=>(show z∈P∩F from eq ▸ Z).2) X
  have hp : x∈H.HplusClosed ↔ x∉P := by
    change x∈frontier P ↔ _
    rw [frontier,po.interior_eq]
    exact ⟨fun h=>h.2,fun h=>⟨p,h⟩⟩
  have hf : x∈H.HminusClosed ↔ x∉F := by
    change x∈frontier F ↔ _
    rw [frontier,fo.interior_eq]
    exact ⟨fun h=>h.2,fun h=>⟨f,h⟩⟩
  refine ⟨by rw [eq];rfl,?_,?_,?_⟩
  · change (x∈H.HminusClosed ∧ x∈P) ↔ _
    rw [hf,and_comm]
  · change (x∈H.HplusClosed ∧ x∈F) ↔ _
    rw [hp]
  · change (x∈H.HplusClosed ∧ x∈H.HminusClosed) ↔ _
    rw [hp,hf]

variable [MeasurableSpace M] [BorelSpace M]

/-- The witness of a separated original branch retains the literal
spatial epigraph test in its same jointly continued corner box.
It is important to retain this, not just equality of first jets at
the basepoint when two exterior branches project there. -/
theorem ClassificationInput.actualS1_selected_original_label_keeps_native_epigraph_side
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp : l.point∈H.HplusClosed) (hm : l.point∈H.HminusClosed) :
    let p := l.point
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ side : Set M, IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
      ∀ᶠ q in 𝓝 p, q∈side ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside := by
  intro p
  have hc := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have build (D : H.OriginalOneSideCornerJetBox p)
      (W : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
      (A : Set M) (AA : l.germ=𝓝[A] p)
      (qA : ∀ᶠ q in 𝓝 p, q∈A ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) :
      ∃ D : H.OriginalOneSideCornerJetBox p,
        FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
        ∃ side : Set M, IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
        ∀ᶠ q in 𝓝 p, q∈side ↔
          D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
            (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside := by
    obtain ⟨side,_f,_g,SO,SC,SS,SQ,_⟩ := D.actual_corner_same_original_ambient_signed_defining_germ
    have e : 𝓝[A] p=𝓝[side] p := by
      apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
      filter_upwards [qA,SQ] with q A' S'
      exact propext (A'.trans S'.symm)
    exact ⟨D,W,side,SO,SC,SS,AA.trans e,SQ⟩
  obtain ⟨B,W,U,FU,PU,QU,hn,one|⟨D,FD,PD,QD,he⟩⟩ :=
    H.original_corner_shared_actual_jet_boxes_keep_same_future_column hp hm hc
  · have U' : FutureTimelike H.g H.timeDirection p (chartBackward p p (U.frame (1,0))) := by rwa [FU]
    have pos : ∀ᶠ x in 𝓝 (0:SpaceModel), 0<(U.bPlus-U.bMinus) x →
          0<fderiv ℝ (U.bPlus-U.bMinus) x U.axis := by
      filter_upwards [one,ball_mem_nhds (0:SpaceModel) B.R_pos] with x h hx hg
      rw [PU,QU] at hg ⊢
      exact h hx hg
    obtain ⟨C,E,read⟩ := U.original_corner_one_actual_quadrant_makes_exact_branch_germ pos
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with a|a
    · exact build U U' C.pos a.2 read
    · rw [E,closure_empty] at a
      exact a.1.elim
  · have U' : FutureTimelike H.g H.timeDirection p (chartBackward p p (U.frame (1,0))) := by rwa [FU]
    have D' : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) := by rwa [FD]
    obtain ⟨C,hA,hB⟩ := U.original_corner_two_actual_opposite_quadrants_make_exact_branch_germs D
      (FU.trans FD.symm) he (PD.trans PU.symm) (QD.trans QU.symm) hn
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with a|a
    · exact build U U' C.pos a.2 hA
    · exact build D D' C.neg a.2 hB

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_chronology_exact_strata_on_exterior_closure
#print axioms EMClassification.ClassificationInput.actualS1_selected_original_label_keeps_native_epigraph_side

