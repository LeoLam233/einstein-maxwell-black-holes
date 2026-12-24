import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_REAL_TAIL_ELECTROVAC_R7
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_PHYSICAL_FRAME_PRODUCTION_R8

/-! The constant rest transformation retains the physical equations
on the same fields in all slots, not just in the leading matrix. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_two_matrix_pull_preserves_symmetry
    (J P:FourMatrix) (D:P.transpose=P) :
    (J.transpose*P*J).transpose=J.transpose*P*J := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,D,Matrix.mul_assoc]

theorem norm_actual_two_matrix_pull_preserves_alternating
    (J P:FourMatrix) (D:P.transpose= -P) :
    (J.transpose*P*J).transpose= -(J.transpose*P*J) := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,D,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

theorem ClassificationInput.norm_actual_preharmonic_same_fields_is_electrovac
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:SpaceModel) :
    ∃ R≥H.R,∀ z:SpaceTimeModel,
      R<‖normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm z)‖→
      EinsteinMaxwellAt (H.normActualSamePhysicalPreharmonicRestMetric a a0 m)
        (actualCoordinatePull (normOriginalRestActualFourFrame a a0 m).symm
          (H.normRealTailWrittenTensor H.F)) z := by
  obtain ⟨R₁,RH₁,E⟩ := H.norm_actual_original_written_tail_is_same_electrovac
  obtain ⟨R₂,RH₂,Floor⟩ := H.tailSpatial_floor
  let R:=max R₁ R₂
  have RH : H.R≤R := RH₁.trans (le_max_left _ _)
  let Y:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(normOriginalRestActualFourFrame a a0 m).symm
  let O:={x:SpaceTimeModel|R<‖normOriginalRestDensitySpatialCL x‖}
  let V:=Y ⁻¹' O
  let g:Cov2:=H.normRealTailWrittenTensor H.g
  let F:Cov2:=H.normRealTailWrittenTensor H.F
  have hO : IsOpen O := isOpen_lt continuous_const normOriginalRestDensitySpatialCL.continuous.norm
  have hV : IsOpen V := hO.preimage Y.continuous
  have Sz (x:SpaceTimeModel) (X:x∈O) : H.R<‖normOriginalRestDensitySpatialCL x‖ := RH.trans_lt X
  have GS (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>g y i j) O := fun y X=>
    (H.norm_real_original_tail_written_same_tensor_smooth H.g H.g_smooth H.metric_stationary y (Sz y X) i j).contDiffWithinAt
  have FS (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>F y i j) O := fun y X=>
    (H.norm_real_original_tail_written_same_tensor_smooth H.F H.F_smooth H.field_stationary y (Sz y X) i j).contDiffWithinAt
  have GSym (x:SpaceTimeModel) : (g x).transpose=g x := by
    ext i j
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have FAlt (x:SpaceTimeModel) (_:x∈O) : (F x).transpose= -F x :=
    H.norm_raw_original_stationary_tensor_twoby_two_alternates x
  have GNeg (x:SpaceTimeModel) (X:x∈O) : (g x).det<0 := by
    obtain ⟨A,U,hg⟩ := H.norm_raw_original_stationary_tensor_true_lorentz_frame x (Sz x X)
      (Floor _ ((le_max_right R₁ R₂).trans_lt X))
    change Matrix.det (H.normRealTailWrittenTensor H.g x)<0
    rw [hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    nlinarith only [sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp U)]
  refine ⟨R,RH,?_⟩
  intro z Z
  exact norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart g F Y V O hV hO
    Y.toContinuousLinearMap.contDiff.contDiffOn (fun _ X=>X)
    (fun z _=>norm_actual_rest_affine_inverse_chartJacobian_unit a a0 m z)
    GS FS GSym FAlt GNeg (fun y X=>E y ((le_max_left R₁ R₂).trans_lt X)) z Z

end
end EMClassification
#print axioms EMClassification.norm_actual_two_matrix_pull_preserves_symmetry
#print axioms EMClassification.norm_actual_two_matrix_pull_preserves_alternating
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_same_fields_is_electrovac
