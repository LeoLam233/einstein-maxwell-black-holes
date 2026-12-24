import TOD2_NORM_HARMONIC_ACTUAL_TRUE_REST_FOUR_COORDINATE_MAP_R3
import TOD2_NORM_HARMONIC_ACTUAL_RAW_STATIONARY_PHYSICAL_SIGNATURE_R4
import TOD4_AF_ORIGINAL_PRIMITIVE_TRACE_R3

/-! The original electric or magnetic scalar restricted to the
same selected section has precisely the original physical
contraction in the old stationary and new constant rest chart. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normOriginalSameTailPotential
    (H:ClassificationInput (M:=M) (S:=S)) (f:M→ℝ) (z:SpaceTimeModel) : ℝ :=
  f (H.selectedEnd.ι (normOriginalRestDensitySpatialCL z))

def ClassificationInput.normOriginalSameRestPotential
    (H:ClassificationInput (M:=M) (S:=S)) (f:M→ℝ) (a:ℝ) (a0:0<a)
    (m:SpaceModel) (z:SpaceTimeModel) : ℝ :=
  a⁻¹*H.normOriginalSameTailPotential f ((normOriginalRestActualFourFrame a a0 m).symm z)

theorem ClassificationInput.norm_actual_same_tail_potential_hasFDerivAt
    (H:ClassificationInput (M:=M) (S:=S)) (B:MetricField M) (f:M→ℝ)
    (Alt:IsAlternating B)
    (F:∀x∈H.outside,HasMFDerivAt STModel RModel f x (B x (H.T x)))
    (z:SpaceTimeModel) (X:H.R<‖normOriginalRestDensitySpatialCL z‖) :
    HasFDerivAt (H.normOriginalSameTailPotential f)
      (chartB (H.normRealTailWrittenTensor B) z (eAxis 0)) z := by
  let P:=normOriginalRestDensitySpatialCL
  let x:=P z
  let y:=H.selectedEnd.ι x
  let D:=originalTailMaxwellContraction H B x
  have FD := (actualOriginalTailPrimitive_hasFDerivAt H B f F x X).comp z P.hasFDerivAt
  let Q:Cov2:=H.normRealTailWrittenTensor B
  have DA : D.comp P=chartB Q z (eAxis 0) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [←sum_smul_eAxis w]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _=>congrArg (fun s:ℝ=>w i*s) ?_)
    rw [chartB_axes,ContinuousLinearMap.comp_apply]
    unfold Q ClassificationInput.normRealTailWrittenTensor
    rw [norm_original_tail_frame_symm_space_reads_native_projection,norm_original_tail_frame_symm_time_axis]
    revert i
    refine Fin.cases ?_ (fun i=>?_)
    · rw [norm_original_actual_rest_density_spatialCL_zero]
      have W : mfderiv CutModel STModel H.selectedEnd.ι x (0:SpaceModel)=0 :=
        (mfderiv CutModel STModel H.selectedEnd.ι x).map_zero
      have K : B (H.selectedEnd.ι (normOriginalRestDensitySpatialCL z))
          (H.T (H.selectedEnd.ι (normOriginalRestDensitySpatialCL z)))
          (H.T (H.selectedEnd.ι (normOriginalRestDensitySpatialCL z)))=0 := Alt _ _
      simp [ClassificationInput.normRealFlowCutTensor,D,x,P,W,
        norm_original_tail_frame_symm_time_axis,K]
    · rw [norm_original_actual_rest_density_spatialCL_succ,norm_original_tail_frame_symm_space_axis]
      have W : mfderiv CutModel STModel H.selectedEnd.ι x (0:SpaceModel)=0 :=
        (mfderiv CutModel STModel H.selectedEnd.ι x).map_zero
      simp [ClassificationInput.normRealFlowCutTensor,originalTailMaxwellContraction,D,x,P,W]
      rfl
  change HasFDerivAt (H.normOriginalSameTailPotential f) (chartB Q z (eAxis 0)) z
  rw [←DA]
  exact FD

theorem ClassificationInput.norm_actual_same_rest_potential_reads_true_scaled_contraction
    (H:ClassificationInput (M:=M) (S:=S)) (B:MetricField M) (f:M→ℝ)
    (Alt:IsAlternating B)
    (F:∀x∈H.outside,HasMFDerivAt STModel RModel f x (B x (H.T x)))
    (a:ℝ) (a0:0<a) (m:SpaceModel) (z:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm z)‖) :
    let J:=(normOriginalRestActualFourFrame a a0 m).symm
    HasFDerivAt (H.normOriginalSameRestPotential f a a0 m)
      (chartB (actualCoordinatePull J (H.normRealTailWrittenTensor B)) z (eAxis 0)) z := by
  intro J
  let Q:Cov2:=H.normRealTailWrittenTensor B
  have D := H.norm_actual_same_tail_potential_hasFDerivAt B f Alt F (J z) X
  have E := (D.comp z J.toContinuousLinearMap.hasFDerivAt).const_mul a⁻¹
  have G :
      a⁻¹ • ((chartB Q (J z) (eAxis 0)).comp J.toContinuousLinearMap)=
        chartB (actualCoordinatePull J Q) z (eAxis 0) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [←sum_smul_eAxis w]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _=>congrArg (fun s:ℝ=>w i*s) ?_)
    rw [chartB_axes]
    unfold actualCoordinatePull
    rw [norm_original_rest_four_inverse_jacobian_is_constant,fluxTransferMatrix_pair]
    change a⁻¹*chartB Q (J z) (eAxis 0) (J (eAxis i))=
      chartB Q (J z) (J (eAxis 0)) (J (eAxis i))
    rw [norm_original_rest_four_coefficients_are_true_time_scale,map_smul,_root_.smul_apply,smul_eq_mul]
  rw [←G]
  exact E

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_same_tail_potential_hasFDerivAt
#print axioms EMClassification.ClassificationInput.norm_actual_same_rest_potential_reads_true_scaled_contraction

