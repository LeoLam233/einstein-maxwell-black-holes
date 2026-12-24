import TOD2_NORM_ORIGINAL_TAIL_WRITTEN_TENSOR_MATRIX_R5
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_STATIONARY_MATRIX_R2
import TOD2_NORM_HARMONIC_ACTUAL_STATIONARY_DENSITY_NATIVE_R3

/-! The four-by-four raw metric with the proved AF two jets is
exactly the physical tail-flowbox metric, including the original
mixed time-space row. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_original_tail_frame_symm_time_axis :
    normOriginalTailFrame.symm (eAxis (0:Ix4))=(1,(0:SpaceModel)) := by
  apply Prod.ext
  · change (1:ℝ)*(eAxis 0) 0=1
    simp [eAxis]
  · apply PiLp.ext
    intro i
    change (eAxis 0) i.succ=0
    simp [eAxis]

theorem norm_original_tail_frame_symm_space_axis (j:Ix3) :
    normOriginalTailFrame.symm (eAxis j.succ)=(0,endUnitAxis j) := by
  apply Prod.ext
  · change (1:ℝ)*(eAxis j.succ) 0=0
    simp [eAxis,Ne.symm (Fin.succ_ne_zero j)]
  · apply PiLp.ext
    intro i
    change (eAxis j.succ) i.succ=(endUnitAxis j) i
    simp [eAxis,endUnitAxis,eq_comm]

theorem norm_original_tail_frame_symm_space_reads_native_projection (z:SpaceTimeModel) :
    (normOriginalTailFrame.symm z).2=normOriginalRestDensitySpatialCL z := by
  apply PiLp.ext
  intro j
  let L:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Ix3=>ℝ) j
  change z j.succ=L (∑a:Ix3,z a.succ • endUnitAxis a)
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_smul]
    simp [L,endUnitAxis]
  · intro i _ I
    rw [map_smul]
    simp [L,endUnitAxis,I]
  · simp

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_g_is_symmetric_at_physical_tangents
    (H:ClassificationInput (M:=M) (S:=S)) (x:M) (u v:TVec x) : H.g x u v=H.g x v u := by
  obtain ⟨A,G⟩ := H.lorentz x
  rw [G u v,G v u,mul_comm (A u 0)]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

set_option maxHeartbeats 2100000 in
theorem ClassificationInput.norm_original_raw_stationary_true_pullback_matrix
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL z‖) :
    H.normRealTailWrittenTensor H.g z=H.normOriginalRawStationaryMetricAt (normOriginalRestDensitySpatialCL z) := by
  let x:=normOriginalRestDensitySpatialCL z
  let y:=H.selectedEnd.ι x
  have Sym (u v:TVec y) : H.g y u v=H.g y v u :=
    H.norm_original_g_is_symmetric_at_physical_tangents y u v
  have S (i j:Ix3) : H.endMetric x i j=H.g y
      (mfderiv CutModel STModel H.selectedEnd.ι x (endUnitAxis i))
      (mfderiv CutModel STModel H.selectedEnd.ι x (endUnitAxis j)) :=
    endH_is_actual_pair H.g H.selectedEnd.ι x
      (H.selectedEnd.smooth.contMDiffAt
        ((isOpen_lt continuous_const continuous_norm : IsOpen {w:SpaceModel|H.selectedEnd.R₀<‖w‖}).mem_nhds
          (H.beyond_original_radius.trans X))) i j
  ext i j
  unfold ClassificationInput.normRealTailWrittenTensor
  rw [norm_original_tail_frame_symm_space_reads_native_projection]
  have Z0 : mfderiv CutModel STModel H.selectedEnd.ι (normOriginalRestDensitySpatialCL z) (0:SpaceModel)=0 :=
    (mfderiv CutModel STModel H.selectedEnd.ι _).map_zero
  revert i j
  refine Fin.cases ?_ (fun i=>?_)
  · refine Fin.cases ?_ (fun j=>?_)
    · simp [norm_original_tail_frame_symm_time_axis,ClassificationInput.normRealFlowCutTensor,
        ClassificationInput.normOriginalRawStationaryMetricAt,ClassificationInput.normOriginalActualStationarySquare,Z0]
    · rw [norm_original_tail_frame_symm_time_axis,norm_original_tail_frame_symm_space_axis]
      simp [ClassificationInput.normRealFlowCutTensor,ClassificationInput.normOriginalRawStationaryMetricAt,
        ClassificationInput.normOriginalGlobalKillingRows,ClassificationInput.normOriginalGlobalCutFrame,Z0]
  · refine Fin.cases ?_ (fun j=>?_)
    · rw [norm_original_tail_frame_symm_time_axis,norm_original_tail_frame_symm_space_axis]
      simpa [ClassificationInput.normRealFlowCutTensor,ClassificationInput.normOriginalRawStationaryMetricAt,
        ClassificationInput.normOriginalGlobalKillingRows,ClassificationInput.normOriginalGlobalCutFrame,Z0] using
        Sym (mfderiv CutModel STModel H.selectedEnd.ι x (endUnitAxis i)) (H.T y)
    · rw [norm_original_tail_frame_symm_space_axis,norm_original_tail_frame_symm_space_axis]
      simpa [ClassificationInput.normRealFlowCutTensor,ClassificationInput.normOriginalRawStationaryMetricAt] using
        (S i j).symm

end
end EMClassification
#print axioms EMClassification.norm_original_tail_frame_symm_space_reads_native_projection
#print axioms EMClassification.ClassificationInput.norm_original_raw_stationary_true_pullback_matrix

