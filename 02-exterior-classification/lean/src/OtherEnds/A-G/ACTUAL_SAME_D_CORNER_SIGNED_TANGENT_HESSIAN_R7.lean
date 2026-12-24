import TOD6_OTHER_END_ACTUAL_WRITTEN_SHEET_HESSIAN_ENTIRE_KERNEL_R7
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_TG_AT_LIP_CENTER_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The same chosen original corner's continued signed functions have
the correct ambient covariant tangent Hessian on both true axes. -/
theorem other_end_actual_same_D_corner_signed_functions_tangent_hessian
    (D : H.OriginalOneSideCornerJetBox p) (sgn : ℝ) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    ∀ c ∈ ({D.upperSpatialContinuation,D.lowerSpatialContinuation}: Set (SpaceModel → ℝ)),
      let f := fun q : SpaceTimeModel => sgn*((D.frame.symm (q-z)).1-c (D.frame.symm (q-z)).2)
      ∀ u v : SpaceTimeModel,
        originalCornerAmbientConormal D.frame (fderiv ℝ c 0) u = 0 →
        originalCornerAmbientConormal D.frame (fderiv ℝ c 0) v = 0 →
        fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (chartGamma G z u v) := by
  intro z G c hC
  have hD := D.same_box_center_continuations_have_original_first_jet
  have hT := D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have hTime0 : D.timeActualLip 0 = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  rw [hTime0,D.spatialActualLip_zero] at hT
  have hJet : c 0 = 0 ∧ ContDiffAt ℝ ∞ c 0 := by
    rcases (show c = D.upperSpatialContinuation ∨ c = D.lowerSpatialContinuation from by
      simpa only [mem_insert_iff,mem_singleton_iff] using hC) with h|h
    · rw [h]; exact ⟨hT.1.symm,hD.1.1⟩
    · rw [h]; exact ⟨hT.2.symm,hD.2.1⟩
  exact other_end_actual_same_written_sheet_signed_hessian_on_entire_kernel
    G D.frame z c hJet.1 hJet.2 sgn (D.same_box_actual_two_extended_sheets_second_tangent_at_lip_center c hC)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_same_D_corner_signed_functions_tangent_hessian