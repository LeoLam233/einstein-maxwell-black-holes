import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_HODGE_SAME_PHYSICAL_FIELDS_R7
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_PHYSICAL_FRAME_PRODUCTION_R8
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem norm_actual_preharmonic_signed_dual_is_smooth
    (O:Set SpaceTimeModel) (g F:Cov2) (σ:ℝ)
    (GS:∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (FS:∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>F x i j) O)
    (GN:∀x∈O,(g x).det<0) (i j:Ix4) :
    ContDiffOn ℝ ∞ (fun x=>restWrittenSignedDual σ g F x i j) O := by
  have G (a b:Ix4) := actualMatrix_inverse_coefficient_contDiffOn O g GS (fun x X=>(GN x X).ne) a b
  have hd : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (-(g x).det)/2) O :=
    (((actualMatrix_det_contDiffOn O g GS).neg).sqrt (fun x X=>neg_ne_zero.mpr (GN x X).ne)).div_const 2
  have A (a b:Ix4) : ContDiffOn ℝ ∞ (fun x=>raiseTwo g F x a b) O := by
    simp only [raiseTwo_matrix_product,Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _=>
      (ContDiffOn.sum (fun l _=>(G a l).mul (FS l k))).mul (G b k))
  unfold restWrittenSignedDual
  simp only [Matrix.smul_apply,smul_eq_mul,hodgeTwo]
  exact contDiffOn_const.mul (hd.mul (ContDiffOn.sum (fun a _=>
    ContDiffOn.sum (fun b _=>contDiffOn_const.mul (A a b)))))

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_preharmonic_hodge_is_same_physical_dual
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (a:ℝ) (a0:0<a) (m:SpaceModel) (R:ℝ) (RH:H.R≤R)
    (Floor:∀x:SpaceModel,R<‖x‖→H.TailFloor x) :
    let J:=(normOriginalRestActualFourFrame a a0 m).symm
    let g:=H.normActualSamePhysicalPreharmonicRestMetric a a0 m
    let F:=actualCoordinatePull J (H.normRealTailWrittenTensor H.F)
    let B:=actualCoordinatePull J (H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F))
    ∃ σ:ℝ,(σ=1∨σ= -1)∧∀ z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL (J z)‖→
      B z=restWrittenSignedDual σ g F z := by
  intro J g F B
  obtain ⟨s,S,BD⟩ := H.norm_actual_raw_tail_signed_hodge_reads_original_same_dual o R RH Floor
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
  refine ⟨σ,S',?_⟩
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
#print axioms EMClassification.norm_actual_preharmonic_signed_dual_is_smooth
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_hodge_is_same_physical_dual
