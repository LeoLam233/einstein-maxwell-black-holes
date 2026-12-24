import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_LIP_IMMERSION_SPACELIKE
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_H_ONE_EMBEDDED_LIP_R3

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

/-- Positive definiteness at the center of the actual original common lip,
with both exact physical zero directions read in the same original box. -/
theorem same_box_actual_lip_center_is_spacelike (D : H.OriginalOneSideCornerJetBox p) :
    ∀ w : OriginalCornerTransversePlane D.axis, w ≠ 0 →
      let z := extChartAt STModel p p
      let v := fderiv ℝ (fun y => z+D.frame (D.timeActualLip y,D.spatialActualLip y)) 0 w
      0 < chartB (coordTensor H.g p) z v v := by
  let V := OriginalCornerTransversePlane D.axis
  let z := extChartAt STModel p p
  let A : V →L[ℝ] SpaceModel := V.subtypeL
  let u := fun y : SpaceModel => D.bPlus (D.lip y • D.axis+y)
  have hu0 : u 0 = 0 := by simp only [u,D.lip0,zero_smul,add_zero,D.hp0]
  have hz0 : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hz : z+D.frame (u 0,D.lip 0 • D.axis) ∈ (extChartAt STModel p).target := by
    rw [hu0,D.lip0,zero_smul,←Prod.zero_eq_mk,map_zero,add_zero]
    exact hz0
  obtain ⟨_,_,_,_,_,hXI,_⟩ :=
    horizon_corner_actual_smooth_lip_restricts_to_true_transverse_embedding p z D.frame D.axis D.unit_axis
      D.lip u D.same_box_lip_and_time_contDiffAt.1 D.same_box_lip_and_time_contDiffAt.2 hz
  have huC : ContDiffAt ℝ ∞ u (A (0:V)) := by
    simpa only [map_zero] using D.same_box_lip_and_time_contDiffAt.2
  have haC : ContDiffAt ℝ ∞ D.lip (A (0:V)) := by
    simpa only [map_zero] using D.same_box_lip_and_time_contDiffAt.1
  have hXu : DifferentiableAt ℝ D.spatialActualLip (0:V) :=
    (((haC.comp 0 A.contDiff.contDiffAt).smul contDiffAt_const).add A.contDiff.contDiffAt).differentiableAt (by simp)
  have hu' : DifferentiableAt ℝ D.timeActualLip (0:V) :=
    (huC.comp 0 A.contDiff.contDiffAt).differentiableAt (by simp)
  have huZ : D.timeActualLip (0:V) = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  have hPos := D.same_box_center_actual_normal_data
  have hJ := D.same_box_center_continuations_have_original_first_jet
  have hE := D.physical_time_lip_eventually_reads_both_original_continuations
  have hTarget : z+D.frame (D.timeActualLip (0:V),D.spatialActualLip (0:V)) ∈
      (extChartAt STModel p).target := by
    rwa [huZ,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hDerP : DifferentiableAt ℝ D.upperSpatialContinuation (D.spatialActualLip (0:V)) := by
    rw [D.spatialActualLip_zero]
    exact hJ.1.1.differentiableAt (by simp)
  have hDerQ : DifferentiableAt ℝ D.lowerSpatialContinuation (D.spatialActualLip (0:V)) := by
    rw [D.spatialActualLip_zero]
    exact hJ.2.1.differentiableAt (by simp)
  have hinj : Injective (fderiv ℝ (fun y : V => z+D.frame
      (D.timeActualLip y,D.spatialActualLip y)) (0:V)) := by
    have hh : (fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)) =
        fun y : V => z+D.frame (u (A y),A y+D.lip (A y) • D.axis) := by
      funext y
      change z+D.frame (u (A y),D.lip (A y) • D.axis+A y) =
        z+D.frame (u (A y),A y+D.lip (A y) • D.axis)
      rw [add_comm (D.lip (A y) • D.axis) (A y)]
    rw [hh]
    exact hXI
  dsimp only at hPos
  have hGap : fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip (0:V)) D.axis <
      fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip (0:V)) D.axis := by
    rw [D.spatialActualLip_zero,hJ.1.2,hJ.2.2]
    have hP := original_corner_ambient_conormal_reads_physical_columns D.frame
      (originalCornerVerticalSlopeRead (D.jp 0).2) D.axis
    have hQ := original_corner_ambient_conormal_reads_physical_columns D.frame
      (originalCornerVerticalSlopeRead (D.jq 0).2) D.axis
    have h := hPos.2.2.1
    change originalCornerAmbientConormal D.frame (originalCornerVerticalSlopeRead (D.jp 0).2) (D.frame (0,D.axis)) <
      originalCornerAmbientConormal D.frame (originalCornerVerticalSlopeRead (D.jq 0).2) (D.frame (0,D.axis)) at h
    rw [hP.2,hQ.2] at h
    exact neg_lt_neg_iff.mp h
  have hTh := horizon_corner_original_immersed_lip_is_spacelike H.g H.lorentz p D.frame z D.axis
    D.upperSpatialContinuation D.lowerSpatialContinuation D.spatialActualLip D.timeActualLip (0:V)
    hXu hu' hDerP hDerQ (hE.mono (fun _ h => h.1)) (hE.mono (fun _ h => h.2)) hTarget hGap
  have hResult := hTh
    (by dsimp only; rw [huZ,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero,hJ.1.2]; exact hPos.2.2.2.1)
    (by dsimp only; rw [huZ,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero,hJ.2.2]; exact hPos.2.2.2.2)
    hinj
  intro w hw
  have h := hResult w hw
  dsimp only at h ⊢
  rwa [huZ,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero] at h

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_lip_center_is_spacelike
