import TOD6_OTHER_END_ACTUAL_SAME_LIP_BOTH_KERNELS_GIVE_TANGENT_FIELD
import TOD6_OTHER_END_ACTUAL_FIXED_LIP_LABEL_AND_SCALAR_DERIVATIVES_R2
import TOD6_OTHER_END_ACTUAL_TRUE_LIP_GLOBAL_LINEAR_LABEL_READ_R3
import TOD6_OTHER_END_ACTUAL_SIGNED_FUNCTIONS_READ_SAME_NEAR_LIP_R2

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

/-- Differentiate a true written field tangent to the whole same lip
germ. Its ambient covariant derivative in each lip direction remains
in the two original normal kernels. -/
theorem other_end_actual_same_lip_tangent_field_true_covariant_kernel
    (D : H.OriginalOneSideCornerJetBox p) (W : SpaceTimeModel → SpaceTimeModel) :
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    DifferentiableAt ℝ W z →
    (∀ᶠ y in 𝓝 (0:V), W (j y) ∈ (fderiv ℝ j y).range) →
    ∀ u : V, let A := fderiv ℝ W z (fderiv ℝ j 0 u)+chartGamma G z (fderiv ℝ j 0 u) (W z)
      qNeg A = 0 ∧ qPos A = 0 := by
  intro V z G j qNeg qPos hW hTang
  have hz0 : j 0 = z := by
    have ht0 : D.timeActualLip 0 = 0 := by
      change D.bPlus (D.spatialActualLip 0) = 0; rw [D.spatialActualLip_zero,D.hp0]
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0) = z
    rw [ht0,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hC : ∀ᶠ y in 𝓝 (0:V), ContDiffAt ℝ ∞ j y := by
    filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center] with y hy
    exact contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp y (hy.2.1.prodMk hy.1))
  have hj := hC.self_of_nhds
  have hJ : DifferentiableAt ℝ (fderiv ℝ j) (0:V) :=
    ((hj.of_le (by simp : (1+1:WithTop ENat) ≤ ∞)).fderiv_right_succ).differentiableAt (by simp)
  obtain ⟨P,hP⟩ := D.actual_corner_same_lip_has_fixed_linear_label_projection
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
      have h : fderiv ℝ f (j 0) = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) := hCenter.2.2.1
      simpa only [D.spatialActualLip_zero] using h
    simpa only [he] using h u
  have hPos : ∀ u, qPos (fderiv ℝ j 0 u) = 0 := by
    have h := other_end_actual_lip_scalar_zero_germ_annihilates_all_tangents j 0 g
      (hj.differentiableAt (by simp)) hG (hRows.mono (fun _ h => h.2.1))
    intro u
    have he : fderiv ℝ g (j 0) = -qPos := by
      have h : fderiv ℝ g (j 0) = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) := hCenter.2.2.2
      simpa only [D.spatialActualLip_zero] using h
    exact neg_eq_zero.mp (by simpa only [he,neg_apply] using h u)
  have hTG := D.same_box_actual_lip_second_both_kernel_germs.self_of_nhds
  have hTangP : ∀ᶠ y in 𝓝 (0:V), ∀ u, P (fderiv ℝ j y u) = u :=
    hC.mono (fun y hy => other_end_actual_fixed_linear_label_projection_reads_lip_tangents
      j P z hP y (hy.differentiableAt (by simp)))
  have hTF := other_end_actual_same_lip_all_tangent_connection_in_two_kernels
    G j W P 0 (hj.differentiableAt (by simp)) hJ (hz0.symm ▸ hW) hTangP hTang qNeg qPos
    hNeg hPos
    (fun u v => by simpa only [D.spatialActualLip_zero] using (hTG u v).2)
    (fun u v => by simpa only [D.spatialActualLip_zero] using (hTG u v).1)
  intro u
  simpa only [hz0] using hTF u

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_same_lip_tangent_field_true_covariant_kernel