import TOD6_OTHER_END_ACTUAL_CORNER_AMBIENT_SIGNED_EXACT_FUNCTIONS
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The exact two signed ambient height functions vanish along the
entire same nearby original lip. Their derivatives there remain the
actual signed conormals of the two continued heights. -/
theorem other_end_actual_two_signed_heights_and_conormals_on_same_near_lip
    (D : H.OriginalOneSideCornerJetBox p) (f g : SpaceTimeModel → ℝ)
    (hf : ∀ v, f v = (D.frame.symm (v-extChartAt STModel p p)).1-
      D.lowerSpatialContinuation (D.frame.symm (v-extChartAt STModel p p)).2)
    (hg : ∀ v, g v = D.upperSpatialContinuation (D.frame.symm (v-extChartAt STModel p p)).2-
      (D.frame.symm (v-extChartAt STModel p p)).1) :
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∀ᶠ y in 𝓝 (0:V),
      f (j y) = 0 ∧ g (j y) = 0 ∧
      fderiv ℝ f (j y) = originalCornerAmbientConormal D.frame
        (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) ∧
      fderiv ℝ g (j y) = -originalCornerAmbientConormal D.frame
        (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) := by
  intro V z j
  have hFF := funext hf
  have hGG := funext hg
  filter_upwards [D.physical_time_lip_eventually_reads_both_original_continuations,
    D.same_box_both_graph_continuations_smooth_on_actual_lip_germ] with y hVal hC
  have hR : D.frame.symm (j y-z) = (D.timeActualLip y,D.spatialActualLip y) := by
    change D.frame.symm (z + D.frame _-z) = _
    rw [add_comm z,add_sub_cancel_right,D.frame.symm_apply_apply]
  have hF' := (original_corner_written_height_inequalities_exact_ambient_conormals
    D.frame z (j y) D.lowerSpatialContinuation
    (by rw [hR]; exact hC.2.differentiableAt (by simp))).1.fderiv
  have hG' := (original_corner_written_height_inequalities_exact_ambient_conormals
    D.frame z (j y) D.upperSpatialContinuation
    (by rw [hR]; exact hC.1.differentiableAt (by simp))).2.fderiv
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf,hR,←hVal.2,sub_self]
  · rw [hg,hR,←hVal.1,sub_self]
  · rw [hFF]; simpa only [hR] using hF'
  · rw [hGG]; simpa only [hR] using hG'

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_two_signed_heights_and_conormals_on_same_near_lip