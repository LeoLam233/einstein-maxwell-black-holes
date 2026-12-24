import TOD2_NORM_ACTUAL_RAW_HODGE_NATIVE_ORIENTATION
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_HODGE_R8

namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normActualPreharmonicAmbientOrientation
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (p:M)
    (a:ℝ) (a0:0<a) (m:SpaceModel) (x:SpaceTimeModel) : ℝ :=
  let J:=(normOriginalRestActualFourFrame a a0 m).symm
  H.normTailActualTransferSign o p (J x)*
    restMassActualDetOrientation (fluxTransferMatrix J.toContinuousLinearMap).det

theorem ClassificationInput.norm_actual_preharmonic_hodge_with_native_orientation
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (a:ℝ) (a0:0<a) (m:SpaceModel) (R:ℝ) (RH:H.R≤R)
    (Floor:∀x:SpaceModel,R<‖x‖→H.TailFloor x) :
    let J:=(normOriginalRestActualFourFrame a a0 m).symm
    let g:=H.normActualSamePhysicalPreharmonicRestMetric a a0 m
    let F:=actualCoordinatePull J (H.normRealTailWrittenTensor H.F)
    let B:=actualCoordinatePull J (H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F))
    ∃ σ:ℝ,(σ=1∨σ= -1) ∧
      (∀ z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL (J z)‖→B z=restWrittenSignedDual σ g F z) ∧
      (∀ z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL (J z)‖→
        ∀ p:M,H.normTailPhysicalPoint (J z)∈(extChartAt STModel p).source→
        σ=H.normActualPreharmonicAmbientOrientation o p a a0 m z) := by
  intro J g F B
  obtain ⟨s,S,BD,BS⟩ := H.norm_actual_raw_tail_signed_hodge_with_native_orientation o R RH Floor
  let L:=fluxTransferMatrix J.toContinuousLinearMap
  have eq (z:SpaceTimeModel) : actualChartJacobian J z=L :=
    norm_original_rest_four_inverse_jacobian_is_constant a a0 m z
  have L0 : L.det≠0 := by
    have U := norm_actual_rest_affine_inverse_chartJacobian_unit a a0 m (0:SpaceTimeModel)
    rw [eq 0] at U
    exact isUnit_iff_ne_zero.mp U
  let σ:=s*restMassActualDetOrientation L.det
  have S' : σ=1∨σ= -1 := by
    change s*restMassActualDetOrientation L.det=1∨s*restMassActualDetOrientation L.det= -1
    rcases S with u|u <;> rcases norm_actual_det_sign_unit _ L0 with v|v <;> simp [u,v]
  have SG (z:SpaceTimeModel) (Z:R<‖normOriginalRestDensitySpatialCL (J z)‖)
      (p:M) (hp:H.normTailPhysicalPoint (J z)∈(extChartAt STModel p).source) :
      σ=H.normActualPreharmonicAmbientOrientation o p a a0 m z := by
    have K : R<‖(normOriginalTailFrame.symm (J z)).2‖ := by
      rwa [norm_original_tail_frame_symm_space_reads_native_projection]
    change σ=H.normTailActualTransferSign o p (J z)*restMassActualDetOrientation L.det
    rw [BS (J z) K p hp]
  refine ⟨σ,S',?_,SG⟩
  intro z Z
  let G₀:Cov2:=H.normRealTailWrittenTensor H.g
  let F₀:Cov2:=H.normRealTailWrittenTensor H.F
  let B₀:Cov2:=H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F)
  have read : B₀ (J z)=physicalPointDual (G₀ (J z)) (F₀ (J z)) s := by
    apply BD
    rwa [norm_original_tail_frame_symm_space_reads_native_projection]
  have R0 : H.R<‖normOriginalRestDensitySpatialCL (J z)‖:=RH.trans_lt Z
  obtain ⟨A,U,AG⟩ := H.norm_raw_original_stationary_tensor_true_lorentz_frame (J z) R0 (Floor _ Z)
  have G0 : (G₀ (J z)).det<0 := by
    change Matrix.det (H.normRealTailWrittenTensor H.g (J z))<0
    rw [AG,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    nlinarith only [sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp U)]
  have G1 : (g z).det<0 := actual_coordinatePull_negative_det G₀ J z G0
    (norm_actual_rest_affine_inverse_chartJacobian_unit a a0 m z)
  have LG : g z=L.transpose*G₀ (J z)*L := by
    change (actualChartJacobian J z).transpose*G₀ (J z)*actualChartJacobian J z=_
    rw [eq]
  have LF : F z=L.transpose*F₀ (J z)*L := by
    change (actualChartJacobian J z).transpose*F₀ (J z)*actualChartJacobian J z=_
    rw [eq]
  have P := physicalPointDual_covariant _ _ _ _ L σ s S' S G0 G1 LG LF
    (norm_actual_det_sign_transports_positive s L.det S L0)
  ext i j
  unfold restWrittenSignedDual
  change ((actualChartJacobian J z).transpose*B₀ (J z)*actualChartJacobian J z) i j=
      σ*hodgeTwo g F z i j
  rw [eq,read,←P,physicalPointDual_eq_coord]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_hodge_with_native_orientation


