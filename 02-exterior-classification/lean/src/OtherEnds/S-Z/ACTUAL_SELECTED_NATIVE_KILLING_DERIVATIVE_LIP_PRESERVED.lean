import TOD6_OTHER_END_ACTUAL_SELECTED_CORNER_TRUE_KILLING_LIP_KERNEL_GERM_R3
import TOD6_OTHER_END_ACTUAL_SAME_LIP_TRUE_COVARIANT_KERNEL_R3
import TOD6_OTHER_END_ACTUAL_TRUE_KILLING_DERIVATIVE_EXACT_TWO_FORM_R2
import TOD6_OTHER_END_ACTUAL_CORNER_REAL_CONTINUED_HEIGHTS_SIGNED_NULL_DUALS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- On the original selected label, the actual ∇T carries every physical
lip tangent back into the same two normal kernels. All vectors here
are written in the single chart centered at the actual corner. -/
theorem OriginalKIDEndContext.other_end_actual_selected_corner_native_Killing_derivative_preserves_lip
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hP : l.point ∈ Q.raw.HplusClosed) (hM : l.point ∈ Q.raw.HminusClosed) :
    let p := l.point
    ∃ D : Q.raw.OriginalOneSideCornerJetBox p,
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      let V := OriginalCornerTransversePlane D.axis
      let G := coordTensor Q.raw.g p
      let z := extChartAt STModel p p
      let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      let n₁ := -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
      let n₂ := -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
      let A := anyEnd_normChartNablaAsLinear G (Tod4.writtenGenerator Q.raw.flow p) z
      ∀ u : V, chartB G z n₁ (A (fderiv ℝ j 0 u)) = 0 ∧ chartB G z n₂ (A (fderiv ℝ j 0 u)) = 0 := by
  intro p
  obtain ⟨D,hW,hKT⟩ := Q.raw.other_end_actual_selected_corner_Killing_in_two_original_lip_kernels_on_germ l hP hM
  let V := OriginalCornerTransversePlane D.axis
  let z := extChartAt STModel p p
  let G := coordTensor Q.raw.g p
  let W := Tod4.writtenGenerator Q.raw.flow p
  let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  have hTang := D.other_end_actual_same_lip_two_kernels_produce_physical_tangent_field W
    (hKT.mono (fun _ h => ⟨h.2,h.1⟩))
  have hz : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  obtain ⟨hdW,_,_⟩ := Q.other_end_actual_real_Killing_derivative_reads_same_two_form p z hz
  have hCov := D.other_end_actual_same_lip_tangent_field_true_covariant_kernel W hdW hTang
  obtain ⟨_,_,_,_,_,_,hN,hUp⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  refine ⟨D,hW,?_⟩
  intro V' G' z' J n₁ n₂ A u
  obtain ⟨hv,hw⟩ := hCov u
  change originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    (A (fderiv ℝ J 0 u)) = 0 at hv
  change originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    (A (fderiv ℝ J 0 u)) = 0 at hw
  constructor
  · rw [hN] at hv
    exact neg_eq_zero.mp hv
  · have h := hUp (A (fderiv ℝ J 0 u))
    rw [neg_apply,hw,neg_zero] at h
    exact h.symm

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_selected_corner_native_Killing_derivative_preserves_lip