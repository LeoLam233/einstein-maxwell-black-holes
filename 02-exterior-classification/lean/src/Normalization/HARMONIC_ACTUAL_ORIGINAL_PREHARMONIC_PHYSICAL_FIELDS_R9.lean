import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_ELECTROVAC_R6
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_HODGE_R8
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_TAIL_PRIMITIVE_SMOOTHNESS_R10
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_EXISTENCE_R4
import TOD4_ACTUAL_AF_MAXWELL_FROM_ORIGINAL_INPUT

/-! Actual native input of the harmonic end. The original metric,
field and both chosen original primitives are used literally. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_original_constant_rest_far_cofinal
    (a:ℝ) (a0:0<a) (m:SpaceModel) (T:ℝ) (T0:0≤T) (R₀:ℝ) :
    ∃ R≥R₀,∀ z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL z‖→
      T<‖normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm z)‖ := by
  let q:SpaceModel≃L[ℝ]SpaceModel:=(normOriginalRestSpatialFrame m).symm
  let K:=‖q.symm.toContinuousLinearMap‖
  refine ⟨max R₀ ((1+K)*(T+1)),le_max_left _ _,?_⟩
  intro z Z
  rw [norm_original_rest_four_inverse_spatial_projection]
  let x:=normOriginalRestDensitySpatialCL z
  change T<‖q x‖
  have h : ‖x‖≤K*‖q x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,q.symm_apply_apply,K] using q.symm.toContinuousLinearMap.le_opNorm (q x)
  by_contra! C
  have B := mul_le_mul_of_nonneg_left C (show 0≤K from norm_nonneg _)
  have L := (le_max_right R₀ ((1+K)*(T+1))).trans_lt Z
  change (1+K)*(T+1)<‖x‖ at L
  nlinarith only [h,B,L,T0,show 0≤K from norm_nonneg _]

set_option maxHeartbeats 3100000 in
theorem ClassificationInput.norm_actual_preharmonic_original_stationary_fields
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:SpaceModel) (R₀:ℝ) :
    ∃ R≥R₀,∃ o:ActualOrientationOn H.outside,∃ u v:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel u y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel v y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,u (H.flow.eval t y)=u y ∧ v (H.flow.eval t y)=v y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖u (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖v (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
      ∃ P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R),
      P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 m ∧
      P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m ∧
      P.a=H.normOriginalSameRestPotential u a a0 m ∧
      P.b=H.normOriginalSameRestPotential v a a0 m := by
  obtain ⟨_,_,_,_,o,_,Rₚ,Rₚ0,Cₚ,Cₚ0,u,v,U,V,S,Price⟩ := actualOriginalMaxwell_normalized_from_original_input H
  obtain ⟨T₁,T₁H,Floor⟩ := H.tailSpatial_floor
  obtain ⟨T₂,_,Equations⟩ := H.norm_actual_preharmonic_same_fields_is_electrovac a a0 m
  let T:=max T₁ T₂
  have HT : H.R≤T := T₁H.trans (le_max_left _ _)
  have T0 : 0≤T := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans HT
  obtain ⟨R,RR,Raw⟩ := norm_actual_original_constant_rest_far_cofinal a a0 m T T0 R₀
  let O:=normActualRestPhysicalFarCoordinates R
  let J:=(normOriginalRestActualFourFrame a a0 m).symm
  let g:=H.normActualSamePhysicalPreharmonicRestMetric a a0 m
  let F:=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m
  let B:=actualCoordinatePull J (H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F))
  let e:=H.normOriginalSameRestPotential u a a0 m
  let b:=H.normOriginalSameRestPotential v a a0 m
  have Oo : IsOpen O:=norm_actual_rest_physical_far_open R
  have r₁ (x) (X:x∈O) : T₁<‖normOriginalRestDensitySpatialCL (J x)‖ :=
    (le_max_left _ _).trans_lt (Raw x X)
  have r₂ (x) (X:x∈O) : T₂<‖normOriginalRestDensitySpatialCL (J x)‖ :=
    (le_max_right _ _).trans_lt (Raw x X)
  have rx (x) (X:x∈O) : H.R<‖normOriginalRestDensitySpatialCL (J x)‖ := T₁H.trans_lt (r₁ x X)
  obtain ⟨σ,σ0,BR⟩ := H.norm_actual_preharmonic_hodge_is_same_physical_dual o a a0 m T₁ T₁H Floor
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>g z i j) O :=
    (H.norm_actual_original_same_preharmonic_fields_smooth a a0 m H.g H.g_smooth H.metric_stationary i j).mono rx
  have Fs (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>F z i j) O :=
    (H.norm_actual_original_same_preharmonic_fields_smooth a a0 m H.F H.F_smooth H.field_stationary i j).mono rx
  have Frame (x) (X:x∈O) : ∃ A:FourMatrix,IsUnit A.det∧g x=A.transpose*ηLorentzFour*A :=
    H.norm_actual_preharmonic_frame_is_same_Lorentz a a0 m x (rx x X) (Floor _ (r₁ x X))
  have Gneg (x) (X:x∈O) : (g x).det<0 := by
    obtain ⟨A,D,E⟩ := Frame x X
    rw [E,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    nlinarith only [sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp D)]
  have Gsym (x:SpaceTimeModel) : (g x).transpose=g x := by
    let K:=actualChartJacobian J x
    let G₀ : Cov2 := H.normRealTailWrittenTensor H.g
    change (K.transpose*G₀ (J x)*K).transpose=_
    apply norm_actual_two_matrix_pull_preserves_symmetry
    ext i j
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have Falt (x:SpaceTimeModel) (_:x∈O) : (F x).transpose= -F x := by
    let K:=actualChartJacobian J x
    let F₀ : Cov2 := H.normRealTailWrittenTensor H.F
    change (K.transpose*F₀ (J x)*K).transpose=_
    exact norm_actual_two_matrix_pull_preserves_alternating K _
      (H.norm_raw_original_stationary_tensor_twoby_two_alternates (J x))
  have Gb (x:SpaceTimeModel) (X:x∈O) : g x 0 0<0 :=
    H.norm_actual_preharmonic_time_entry_negative a a0 m x (rx x X)
  have ED (x:SpaceTimeModel) (X:x∈O) : HasFDerivAt e (chartB F x (eAxis 0)) x :=
    H.norm_actual_same_rest_potential_reads_true_scaled_contraction H.F u H.F_alt U
      a a0 m x (rx x X)
  have BD (x:SpaceTimeModel) (X:x∈O) :
      HasFDerivAt b (chartB (restWrittenSignedDual σ g F) x (eAxis 0)) x := by
    have D := H.norm_actual_same_rest_potential_reads_true_scaled_contraction
      (actualOrientedDual o H.g H.F) v (actualOrientedDual_isAlternating o H.g H.F)
      V a a0 m x (rx x X)
    change HasFDerivAt b (chartB B x (eAxis 0)) x at D
    have Bx : B x=restWrittenSignedDual σ g F x := BR x (r₁ x X)
    have E : chartB B x (eAxis 0)=chartB (restWrittenSignedDual σ g F) x (eAxis 0) := by
      rw [norm_actual_physical_stationary_row_as_coordinate_covector,norm_actual_physical_stationary_row_as_coordinate_covector,Bx]
    rwa [E] at D
  let P : RestActualOriginalStationaryFields O :=
    { isOpen := Oo
      g := g
      F := F
      a := e
      b := b
      σ := σ
      sign := σ0
      gSmooth := Gs
      FSmooth := Fs
      aSmooth := norm_actual_same_primitive_smooth_from_actual_tensor_derivative O Oo e F ED (Fs 0)
      bSmooth := norm_actual_same_primitive_smooth_from_actual_tensor_derivative O Oo b
        (restWrittenSignedDual σ g F) BD (norm_actual_preharmonic_signed_dual_is_smooth O g F σ Gs Fs Gneg 0)
      sym := Gsym
      alt := Falt
      neg := Gneg
      timeNeg := Gb
      frame := Frame
      stationary := by
        intro x X i j
        change chartPartial (fun z=>g z i j) x 0=0
        apply norm_actual_true_written_stationary_time_partial_zero _ x
          (((Gs i j x X).contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp))
        intro t
        exact congrArg (fun A:FourMatrix=>A i j) (norm_actual_constant_original_rest_pull_shifts_same_stationary_time
          (H.normRealTailWrittenTensor H.g) a a0 m (H.norm_real_tail_writtenTensor_shifts_same_stationary_time H.g) x t)
      aRead := by
        intro x X i
        unfold chartPartial
        rw [(ED x X).fderiv,chartB_axes]
      bRead := by
        intro x X i
        unfold chartPartial
        rw [(BD x X).fderiv,chartB_axes]
      physical := fun x X=>Equations x (r₂ x X) }
  exact ⟨R,RR,o,u,v,U,V,S,⟨Rₚ,Rₚ0,Cₚ,Cₚ0,Price⟩,P,rfl,rfl,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_original_constant_rest_far_cofinal
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_original_stationary_fields
