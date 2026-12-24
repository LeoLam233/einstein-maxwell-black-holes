import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ORIGINAL_PHYSICAL_HOMEOMORPH_R6
import TOD6_OTHER_END_ACTUAL_QUADRANT_OPEN_KEEPS_SAME_RAW_COORDINATES_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

theorem same_box_selected_original_quadrant_retains_raw_affine_heights
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    ∃ e : OpenPartialHomeomorph M (V × (ℝ × ℝ)), ∃ side : Set M,
      p ∈ e.source ∧ e p = 0 ∧ IsOpen side ∧ side ⊆ H.outside ∧ side ⊆ e.source ∧
      (∀ q ∈ e.source, q ∈ side ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) ∧
      (∀ q ∈ e.source, q ∈ side ↔ e q ∈ originalCornerOpenQuadrant) ∧
      (∀ q ∈ e.source,
        let w := D.sameBoxOriginalWrittenToPhysical.symm q
        let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
        e q = (w.1.1,(w.2-D.lowerSpatialContinuation (T w.1),D.upperSpatialContinuation (T w.1)-w.2))) ∧
      (∀ q ∈ e.source, q ∈ closure side ↔ e q ∈ originalCornerClosedQuadrant) := by
  dsimp only
  let V := OriginalCornerTransversePlane D.axis
  let P := D.sameBoxOriginalWrittenToPhysical
  obtain ⟨E,W,hW,h0W,hWs,hE0,_hInv,hExact,hOpen⟩ :=
    D.same_box_quadrant_open_sign_retains_exact_raw_coordinates
  let e := P.symm.trans (E.restrOpen W hW)
  have hP0 : P 0 = p := D.same_box_original_written_to_physical_zero.2
  have hPsrc : 0 ∈ P.source := D.same_box_original_written_to_physical_zero.1
  have hpT : p ∈ P.target := Eq.mp (congrArg (fun q : M => q ∈ P.target) hP0) (P.map_source hPsrc)
  have hInv0 : P.symm p = 0 :=
    (congrArg (fun q : M => P.symm q) hP0.symm).trans (P.left_inv hPsrc)
  have hpS : p ∈ e.source := by
    change p ∈ P.target ∧ P.symm p ∈ E.source ∩ W
    rw [hInv0]
    exact ⟨hpT,hWs h0W,h0W⟩
  have hRead (q : M) : e q = E (P.symm q) := by
    change (E.restrOpen W hW) (P.symm q) = E (P.symm q)
    rw [OpenPartialHomeomorph.coe_restrOpen]
  let side := e.source ∩ e ⁻¹' (originalCornerOpenQuadrant : Set (V × (ℝ × ℝ)))
  have hQ : IsOpen (originalCornerOpenQuadrant : Set (V × (ℝ × ℝ))) :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hSide : IsOpen side := e.continuousOn.isOpen_inter_preimage e.open_source hQ
  have hS : side ⊆ e.source := inter_subset_left
  have hActual (q : M) (hq : q ∈ e.source) : q ∈ side ↔ e q ∈ originalCornerOpenQuadrant :=
    ⟨fun h => h.2,fun h => ⟨hq,h⟩⟩
  have hLabel (q : M) (hq : q ∈ e.source) : q ∈ side ↔
      D.lip ((P.symm q).1.1:SpaceModel) < (P.symm q).1.2 ∧ q ∈ H.outside := by
    have hqT : q ∈ P.target := hq.1
    have hw : P.symm q ∈ W := hq.2.2
    rw [hActual q hq,hRead]
    have h := hOpen (P.symm q) hw
    have h := h.symm
    change (D.lip ((P.symm q).1.1:SpaceModel) < (P.symm q).1.2 ∧ P (P.symm q) ∈ H.outside ↔
      E (P.symm q) ∈ originalCornerPositiveQuadrant) at h
    rw [P.right_inv hqT] at h
    exact h.symm
  refine ⟨e,side,hpS,by rw [hRead,hInv0,hE0],hSide,?_,hS,hLabel,hActual,?_,?_⟩
  · intro q hq
    exact ((hLabel q hq.1).mp hq).2
  · intro q _
    rw [hRead,hExact]
  · intro q hq
    have h := original_corner_actual_closed_side_reads_same_quadrant e side hActual hq
    rwa [inter_eq_left.mpr hS] at h

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_selected_original_quadrant_retains_raw_affine_heights
