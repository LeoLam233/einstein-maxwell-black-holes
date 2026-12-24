import integration_tod3.SpinActualSpatialAtlasScalar

/-! A signed ADM chart changes the coordinates of the original
horizontal metric. Its scalar curvature is the identical scalar at
the same event, even when the actual Hodge coframe flips one axis. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix SpinClifford SpatialChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 8500000 in
theorem the_actual_unscaled_ADM_intrinsic_curvature_is_unchanged_in_the_same_original_signed_Hodge_mark
    (g h : SpatialCov2) (W : SpaceModel≃L[ℝ]SpaceModel) (ε : Ix3→ℝ)
    (sign : ∀i,ε i=1 ∨ ε i= -1) (cols : ∀ y i,W y i=ε i*y i) (rW : ∀ y,‖W y‖=‖y‖)
    (R B : ℝ)
    (regular : ∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) {y|R<‖y‖})
    (symmetric : ∀ y : SpaceModel,R<‖y‖→∀i j,g y i j=g y j i)
    (positive : ∀ y : SpaceModel,R<‖y‖→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (g y) w)
    (bounded : ∀ y : SpaceModel,R<‖y‖→|actualNativeFullScalarCurvature g y|≤B)
    (same : ∀ y : SpaceModel,R<‖y‖→∀ i j,
      (fun z=>h z i j)=ᶠ[𝓝 y](fun z=>ε i*ε j*g (W z) i j)) :
    ∀ y : SpaceModel,R<‖y‖→actualNativeFullScalarCurvature h y=actualNativeFullScalarCurvature g (W y) ∧
      |actualNativeFullScalarCurvature h y|≤B := by
  let O : Set SpaceModel := {z | R<‖z‖}
  have Oo : IsOpen O := isOpen_lt continuous_const continuous_norm
  have maps : MapsTo W O O := fun y hy=>by change R<‖W y‖; rwa [rW]
  have Wsmooth : ContDiffOn ℝ ∞ (fun y=>W y) O := W.toContinuousLinearMap.contDiff.contDiffOn
  have Jac (y : SpaceModel) : actualChartJacobian W y=Matrix.diagonal ε := by
    have d := W.toContinuousLinearMap.hasFDerivAt (x:=y)
    rw [actual_spatial_written_Jacobian_matches_native W y d.differentiableAt]
    change actualSpatialTransferMatrix (fderiv ℝ W y)=_
    have fd : fderiv ℝ W y=W.toContinuousLinearMap := d.fderiv
    rw [fd]
    ext i j
    rw [actual_spatial_transfer_axis]
    change W (endUnitAxis j) i=_
    rw [cols]
    by_cases e : i=j
    · subst j
      simp [Matrix.diagonal_apply,endUnitAxis,Pi.single_apply]
    · simp [Matrix.diagonal_apply,endUnitAxis,Pi.single_apply,e,Ne.symm e]
  have Ju (y : SpaceModel) (_ : y∈O) : IsUnit (actualChartJacobian W y).det := by
    rw [Jac,Matrix.det_diagonal]
    have nz (i : Ix3) : ε i≠0 := by
      rcases sign i with t|t <;> rw [t] <;> norm_num
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _=>nz i))
  have pull (z : SpaceModel) (i j : Ix3) :
      actualCoordinatePull W g z i j=ε i*ε j*g (W z) i j := by
    have T : (Matrix.diagonal ε).transpose=Matrix.diagonal ε := by
      ext a b
      by_cases e : a=b
      · subst b; simp
      · simp [Matrix.transpose_apply,Matrix.diagonal_apply,e,Ne.symm e]
    rw [actualCoordinatePull,Jac,T,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  intro y hy
  have eq : h=ᶠ[𝓝 y]actualCoordinatePull W g := by
    have all : ∀ᶠ z in 𝓝 y,∀ i j,h z i j=ε i*ε j*g (W z) i j :=
      Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (same y hy i))
    exact all.mono (fun z hz=>Matrix.ext (fun i j=>(hz i j).trans (pull z i j).symm))
  have e : actualNativeFullScalarCurvature h y=actualNativeFullScalarCurvature g (W y) :=
    (actual_native_scalar_curvature_on_same_germ eq).trans
      (actual_spatial_ricci_and_scalar_pull g W O O Oo Oo Wsmooth maps Ju regular
        (fun z hz=>Matrix.ext (fun i j=>symmetric z hz j i)) positive y hy).2
  exact ⟨e,by rw [e];exact bounded (W y) (maps hy)⟩

#print axioms the_actual_unscaled_ADM_intrinsic_curvature_is_unchanged_in_the_same_original_signed_Hodge_mark
end
end EMClassification.Tod3.C30RSeatFlux
