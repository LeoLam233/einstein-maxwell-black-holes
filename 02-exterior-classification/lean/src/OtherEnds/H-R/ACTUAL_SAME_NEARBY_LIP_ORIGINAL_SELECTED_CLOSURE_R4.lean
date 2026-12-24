import TOD6_OTHER_END_ACTUAL_AMBIENT_QUADRANT_RETAINS_EXACT_RAW_HEIGHTS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT

open Set Filter Function Metric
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

/-- The nearby smooth lip lies in the closure of the very same physical
open quadrant selected by the original label. Thus signed-side closure
arguments may be differentiated through all nearby lip labels. -/
theorem other_end_actual_same_nearby_lip_is_in_original_selected_side_closure
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let P := D.sameBoxOriginalWrittenToPhysical
    let J := fun y : V => ((y,D.lip (y:SpaceModel)),D.timeActualLip y)
    ∃ side : Set M, IsOpen side ∧ side ⊆ H.outside ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔
        D.lip ((P.symm q).1.1:SpaceModel) < (P.symm q).1.2 ∧ q ∈ H.outside) ∧
      (∀ᶠ y in 𝓝 (0:V), P (J y) ∈ closure side) := by
  intro V P J
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  obtain ⟨e,A,hp,_he,hO,hOut,_hAS,hLabel,_hOpen,hRead,hClosed⟩ :=
    D.same_box_selected_original_quadrant_retains_raw_affine_heights
  have t0 : D.timeActualLip 0 = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  have hJ0 : J 0 = 0 := by simp [J,D.lip0,t0]
  have hJc : ContinuousAt J (0:V) := by
    change ContinuousAt (fun y : V => ((y,D.lip (y:SpaceModel)),D.timeActualLip y)) 0
    have ha : ContinuousAt (fun y : V => D.lip (y:SpaceModel)) 0 := by
      have ha0 : ContinuousAt D.lip (V.subtypeL (0:V)) := by
        rw [map_zero]
        exact D.same_box_lip_and_time_contDiffAt.1.continuousAt
      exact ha0.comp V.subtypeL.continuous.continuousAt
    have ht : ContinuousAt D.timeActualLip (0:V) :=
      D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds.2.1.continuousAt
    exact (continuousAt_id.prodMk ha).prodMk ht
  have hJT : Tendsto J (𝓝 (0:V)) (𝓝 (0:(V × ℝ) × ℝ)) := by
    simpa only [hJ0] using hJc.tendsto
  have hPS : (0:((V × ℝ) × ℝ)) ∈ P.source := D.same_box_original_written_to_physical_zero.1
  have hP0 : P 0 = p := D.same_box_original_written_to_physical_zero.2
  have hP : Tendsto P (𝓝 (0:((V × ℝ) × ℝ))) (𝓝 p) := by
    have hPP : Tendsto P (𝓝 (0:((V × ℝ) × ℝ))) (𝓝 (P 0)) :=
      (P.continuousOn.continuousAt (P.open_source.mem_nhds hPS)).tendsto
    exact Eq.mp (congrArg (fun r : M => Tendsto P (𝓝 (0:((V × ℝ) × ℝ))) (𝓝 r)) hP0) hPP
  refine ⟨A,hO,hOut,(show ∀ᶠ q in 𝓝 p, q ∈ e.source from e.open_source.mem_nhds hp).mono hLabel,?_⟩
  filter_upwards [hJT.eventually (P.open_source.mem_nhds hPS),
    (hP.comp hJT).eventually (e.open_source.mem_nhds hp),
    D.physical_time_lip_eventually_reads_both_original_continuations] with y hy hE hHeights
  have hS : T (J y).1 = D.spatialActualLip y := by
    change (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis =
      D.lip (y:SpaceModel) • D.axis+(y:SpaceModel)
    exact add_comm _ _
  apply (hClosed _ hE).mpr
  have h := hRead _ hE
  change e (P (J y)) =
    ((P.symm (P (J y))).1.1,((P.symm (P (J y))).2-D.lowerSpatialContinuation (T (P.symm (P (J y))).1),
      D.upperSpatialContinuation (T (P.symm (P (J y))).1)-(P.symm (P (J y))).2)) at h
  rw [P.left_inv hy,hS] at h
  change e (P (J y)) = (y,(D.timeActualLip y-D.lowerSpatialContinuation (D.spatialActualLip y),
    D.upperSpatialContinuation (D.spatialActualLip y)-D.timeActualLip y)) at h
  change e (P (J y)) ∈ originalCornerClosedQuadrant
  rw [h,←hHeights.1,←hHeights.2,sub_self]
  exact ⟨le_rfl,le_rfl⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_same_nearby_lip_is_in_original_selected_side_closure