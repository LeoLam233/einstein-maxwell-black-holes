import TOD2_NORM_ACTUAL_PRODUCT_METRIC_KILLING_ROW_VALID_R2
import TOD2_NORM_ACTUAL_PHASE_TWIST_DOUBLE_SCALE_R3
import TOD2_NORM_ACTUAL_PHASE_MATRIX_READ_R5
import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_CLOSED_R9
import TOD2_NORM_ACTUAL_TAIL_TWIST_GERM_TRANSPORT_R9

/-! Rechart the same physical fields into the actual null
phase used by C30R. The phase and the orientation sign
are fixed before choosing any transverse plane height. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4780
set_option maxHeartbeats 4550000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_actual_null_phase_native_time_axis_and_orientation
    (a:ℝ) (A:a≠0) (Q:E→L[ℝ]E) (Qinv:Function.Involutive Q) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    L (eAxis 0)=a⁻¹ • eAxis 0 ∧ (fluxTransferMatrix L).det≠0 := by
  intro L
  constructor
  · apply normOriginalTailFrame.symm.injective
    rw [norm_NullPhaseNative_ordinary_parts,norm_cartesianWrittenTail_actual_time_axis,map_smul]
    rw [norm_cartesianWrittenTail_actual_time_axis]
    simp
  · let B := normNullPhaseNativeSpacetimeLinear a⁻¹ Q
    have inverse : B.comp L=ContinuousLinearMap.id ℝ V4 := by
      apply ContinuousLinearMap.ext
      intro z
      apply normOriginalTailFrame.symm.injective
      change normOriginalTailFrame.symm (B (L z))=normOriginalTailFrame.symm z
      rw [norm_NullPhaseNative_ordinary_parts,norm_NullPhaseNative_ordinary_parts]
      refine Prod.ext ?_ (Qinv _)
      change a⁻¹⁻¹*(a⁻¹*(normOriginalTailFrame.symm z).1)=(normOriginalTailFrame.symm z).1
      rw [inv_inv,←mul_assoc,mul_inv_cancel₀ A,one_mul]
    have H : (writtenCoordMatrix B).det*(writtenCoordMatrix L).det=1 := by
      rw [←Matrix.det_mul,←writtenCoordMatrix_mul,inverse,writtenCoordMatrix_id,Matrix.det_one]
    have W : fluxTransferMatrix L=writtenCoordMatrix L := by
      ext i j
      exact fluxTransferMatrix_apply L i j
    rw [W]
    intro n
    rw [n,mul_zero] at H
    norm_num at H

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_normalized_phase_same_Maxwell_and_twist
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (an:0<a)
    (Q:E→L[ℝ]E) (Qinv:Function.Involutive Q) (Qn:∀x:E,‖Q x‖=‖x‖) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let A := fluxTransferMatrix L
    let g : Cov2 := fun z=>
      let x := (normOriginalTailFrame.symm z).2
      normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q x)
         (H.normActualNormalizedNullShift a Q x) (H.normActualNormalizedSpatialMetric Q x)
    let F : Cov2 := fun z=>Aᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*A
    ∃s:ℝ,(s=1∨s= -1) ∧ 0<s*A.det ∧
      ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
        (chartB F z (eAxis 0)=a⁻¹ • sectionPullOne L H.normRealTailElectricContraction z) ∧
        (chartB (writtenFixedHodge g F 1) z (eAxis 0)=
          (s*a⁻¹) • sectionPullOne L H.normRealTailMagneticContraction z) ∧
        (normNativeSourceTwist g 1 z=(s*(a⁻¹)^2) • sectionPullOne L H.normRealTailTwist z) ∧
        DifferentiableAt ℝ (normNativeSourceTimeOne g) z := by
  intro L A g F
  obtain ⟨T,A0⟩ := norm_actual_null_phase_native_time_axis_and_orientation a an.ne' Q Qinv
  let s : ℝ := if 0<A.det then 1 else -1
  have S : s=1∨s= -1 := by unfold s;split <;> simp
  have O : 0<s*A.det := by
    unfold s
    split
    · simpa
    · rename_i h
      simp only [neg_one_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) A0
  obtain ⟨R,r,valid⟩ := H.norm_actual_original_product_metric_Killing_regular
  refine ⟨s,S,O,R,r,fun z hz=>?_⟩
  let g₀ : Cov2 := H.normRealTailWrittenTensor H.g
  let F₀ : Cov2 := H.normRealTailWrittenTensor H.F
  have p : ContDiffAt ℝ 2 (fun y:V4=>L y) z := L.contDiff.contDiffAt
  have ax (y:V4) : fderiv ℝ (fun w=>L w) y=L := L.hasFDerivAt.fderiv
  have aJ (y:V4) : fluxTransferMatrix (fderiv ℝ (fun w=>L w) y)=A := by rw [ax]
  have far : R<‖(normOriginalTailFrame.symm (L z)).2‖ := by
    rw [norm_NullPhaseNative_ordinary_parts,Qn]
    exact hz
  obtain ⟨rA,gd⟩ := valid (L z) far
  have hC : Continuous (fun y:V4=>‖Q (normOriginalTailFrame.symm y).2‖) :=
    (Q.continuous.comp (continuous_snd.comp normOriginalTailFrame.symm.continuous)).norm
  have D : ∀ᶠ y in 𝓝 z,H.R<‖Q (normOriginalTailFrame.symm y).2‖ := by
    have hzQ : H.R<‖Q (normOriginalTailFrame.symm z).2‖ := by rw [Qn];exact r.trans_lt hz
    exact hC.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hzQ)
  have near : ∀ᶠ y in 𝓝 z,fderiv ℝ (fun w=>L w) y (eAxis 0)=a⁻¹ • eAxis 0 ∧
    let J := fluxTransferMatrix (fderiv ℝ (fun w=>L w) y)
    g y=Jᵀ*(show FourMatrix from g₀ (L y))*J := by
    filter_upwards [D] with y hy
    refine ⟨(ax y).symm ▸ T,?_⟩
    rw [aJ]
    exact H.norm_actual_null_phase_same_stationary_metric_matrix a Q y hy
  have n := near.self_of_nhds
  have ff : F z=(fluxTransferMatrix (fderiv ℝ (fun w=>L w) z))ᵀ*(show FourMatrix from F₀ (L z))*
      fluxTransferMatrix (fderiv ℝ (fun w=>L w) z) := by rw [aJ]
  have o : 0<s*(fluxTransferMatrix (fderiv ℝ (fun w=>L w) z)).det := by rw [aJ];exact O
  have EB := norm_actual_phase_scaled_electric_and_magnetic_rows L g₀ F₀ g F z a s n.1 S o gd n.2 ff
  have K := norm_actual_phase_twist_from_same_metric_double_scale L g₀ g z a s S p rA gd o near
  have hA := (norm_actual_native_KillingTwo_under_time_rescale L g₀ g z a p rA near).1
  exact ⟨EB.1,EB.2,K,hA⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_null_phase_native_time_axis_and_orientation
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_phase_same_Maxwell_and_twist
