import TOD2_NORM_HARMONIC_ACTUAL_TRUE_REST_FOUR_COORDINATE_MAP_R3
import integration_tod3.StationaryActualCoordinateEM

/-! Original and constant-rest charts use the same stationary
orbits. The exact finite translation identity implies the true
time derivative vanishes in each written physical slot. -/
namespace EMClassification
open Set Filter Function Matrix
open EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_tail_writtenTensor_shifts_same_stationary_time
    (H:ClassificationInput (M:=M) (S:=S)) (Q:MetricField M) (z:SpaceTimeModel) (t:ℝ) :
    H.normRealTailWrittenTensor Q (z+t • eAxis 0)=H.normRealTailWrittenTensor Q z := by
  have C : normOriginalRestDensitySpatialCL (z+t • eAxis 0)=normOriginalRestDensitySpatialCL z := by
    rw [map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,add_zero]
  ext i j
  unfold ClassificationInput.normRealTailWrittenTensor
  rw [norm_original_tail_frame_symm_space_reads_native_projection,C,
    norm_original_tail_frame_symm_space_reads_native_projection]

theorem norm_actual_constant_original_rest_pull_shifts_same_stationary_time
    (Q:Cov2) (a:ℝ) (a0:0<a) (m:SpaceModel)
    (H:∀z:SpaceTimeModel,∀t:ℝ,Q (z+t • eAxis 0)=Q z)
    (z:SpaceTimeModel) (t:ℝ) :
    actualCoordinatePull (normOriginalRestActualFourFrame a a0 m).symm Q (z+t • eAxis 0)=
      actualCoordinatePull (normOriginalRestActualFourFrame a a0 m).symm Q z := by
  let C:=normOriginalRestActualFourFrame a a0 m
  unfold actualCoordinatePull
  rw [norm_original_rest_four_inverse_jacobian_is_constant,norm_original_rest_four_inverse_jacobian_is_constant]
  have E : C.symm (z+t • eAxis 0)=C.symm z+(t*a⁻¹) • eAxis 0 := by
    rw [map_add,map_smul,norm_original_rest_four_coefficients_are_true_time_scale,smul_smul]
  change _ * Q (C.symm (z+t • eAxis 0)) * _=_ * Q (C.symm z) * _
  rw [E,H]

theorem norm_actual_true_written_stationary_time_partial_zero
    (f:SpaceTimeModel→ℝ) (z:SpaceTimeModel) (D:DifferentiableAt ℝ f z)
    (H:∀t:ℝ,f (z+t • eAxis 0)=f z) : chartPartial f z 0=0 := by
  let A:=fun t:ℝ=>z+t • eAxis 0
  have A0 : A 0=z := by simp [A]
  have dA : HasDerivAt A (eAxis 0) 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).const_add z
  have F : DifferentiableAt ℝ f (A 0) := A0.symm ▸ D
  have G := F.hasFDerivAt.comp_hasDerivAt 0 dA
  have Eq : f ∘ A = fun _=>f z := funext H
  rw [Eq,A0] at G
  exact G.unique (hasDerivAt_const (0:ℝ) (f z))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_tail_writtenTensor_shifts_same_stationary_time
#print axioms EMClassification.norm_actual_constant_original_rest_pull_shifts_same_stationary_time
#print axioms EMClassification.norm_actual_true_written_stationary_time_partial_zero

