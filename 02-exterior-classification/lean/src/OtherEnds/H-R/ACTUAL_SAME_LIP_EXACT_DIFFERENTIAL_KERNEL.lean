import TOD6_OTHER_END_ACTUAL_FIXED_LIP_LABEL_AND_SCALAR_DERIVATIVES_R2
import TOD6_OTHER_END_ACTUAL_SIGNED_FUNCTIONS_READ_SAME_NEAR_LIP_R2
import TOD6_OTHER_END_ACTUAL_TRUE_LIP_GLOBAL_LINEAR_LABEL_READ_R3
import TOD6_OTHER_END_ACTUAL_SAME_LIP_PARAM_COVERS_ENTIRE_SCREEN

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

/-- The actual original lip differential is a one-to-one parametrization
of the full intersection of the two original covector kernels. -/
theorem other_end_actual_same_lip_differential_exact_two_conormal_kernel
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    Injective (fderiv ℝ j (0:V)) ∧
      ∀ v : SpaceTimeModel, v ∈ (fderiv ℝ j (0:V)).range ↔ qNeg v = 0 ∧ qPos v = 0 := by
  intro V z j qNeg qPos
  have hz0 : j 0 = z := by
    have ht0 : D.timeActualLip 0 = 0 := by
      change D.bPlus (D.spatialActualLip 0) = 0; rw [D.spatialActualLip_zero,D.hp0]
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0) = z
    rw [ht0,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hAt := D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds
  have hj : ContDiffAt ℝ ∞ j (0:V) :=
    contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp 0 (hAt.2.1.prodMk hAt.1))
  obtain ⟨P,hP⟩ := D.actual_corner_same_lip_has_fixed_linear_label_projection
  have hId := other_end_actual_fixed_linear_label_projection_reads_lip_tangents
    j P z hP 0 (hj.differentiableAt (by simp))
  let f := fun v : SpaceTimeModel => (D.frame.symm (v-z)).1-D.lowerSpatialContinuation (D.frame.symm (v-z)).2
  let g := fun v : SpaceTimeModel => D.upperSpatialContinuation (D.frame.symm (v-z)).2-(D.frame.symm (v-z)).1
  have hRows := D.other_end_actual_two_signed_heights_and_conormals_on_same_near_lip f g (fun _ => rfl) (fun _ => rfl)
  have hCenter := hRows.self_of_nhds
  have hF : DifferentiableAt ℝ f (j 0) := by
    rw [hz0]
    have hh := D.same_box_center_continuations_have_original_first_jet.2.1
    have hD := original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
      D.lowerSpatialContinuation (by simpa using hh.differentiableAt (by simp))
    exact hD.1.differentiableAt
  have hG : DifferentiableAt ℝ g (j 0) := by
    rw [hz0]
    have hh := D.same_box_center_continuations_have_original_first_jet.1.1
    have hD := original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
      D.upperSpatialContinuation (by simpa using hh.differentiableAt (by simp))
    exact hD.2.differentiableAt
  have hNeg : ∀ u, qNeg (fderiv ℝ j 0 u) = 0 := by
    have h := other_end_actual_lip_scalar_zero_germ_annihilates_all_tangents j 0 f
      (hj.differentiableAt (by simp)) hF (hRows.mono (fun _ h => h.1))
    intro u
    have he : fderiv ℝ f (j 0) = qNeg := by
      have h' : fderiv ℝ f (j 0) =
          originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) := hCenter.2.2.1
      simpa only [D.spatialActualLip_zero] using h'
    simpa only [he] using h u
  have hPos : ∀ u, qPos (fderiv ℝ j 0 u) = 0 := by
    have h := other_end_actual_lip_scalar_zero_germ_annihilates_all_tangents j 0 g
      (hj.differentiableAt (by simp)) hG (hRows.mono (fun _ h => h.2.1))
    intro u
    have he : fderiv ℝ g (j 0) = -qPos := by
      have h' : fderiv ℝ g (j 0) =
          -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) := hCenter.2.2.2
      simpa only [D.spatialActualLip_zero] using h'
    exact neg_eq_zero.mp (by simpa only [he,neg_apply] using h u)
  refine ⟨(fun u v h => (hId u).symm.trans ((congrArg P h).trans (hId v))),?_⟩
  intro v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨hNeg w,hPos w⟩
  · rintro ⟨hn,hp⟩
    have h := D.other_end_actual_same_lip_parameterization_covers_entire_two_kernel_screen.self_of_nhds v
    exact h (by simpa only [D.spatialActualLip_zero] using hp) (by simpa only [D.spatialActualLip_zero] using hn)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_same_lip_differential_exact_two_conormal_kernel