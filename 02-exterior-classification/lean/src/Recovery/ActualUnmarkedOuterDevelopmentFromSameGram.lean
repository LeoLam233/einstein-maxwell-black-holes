import integration_tod3.RecoveryActualUnmarkedDevelopingHessianIsOriginalConnection

/-! Uniform actual outer development from the same metric Gram and its
true first Cartesian jet. No single globally chosen spinor is required. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_recovery_unmarked_Gram_reads_norm_on_true_vectors
    (Y : SpaceModel→SpaceModel) (x : SpaceModel) (h : SpinRealMatrix)
    (G : (actualNativeSpatialJacobian Y x).transpose*actualNativeSpatialJacobian Y x=h) (v : SpaceModel) :
    ‖fderiv ℝ Y x v‖^2=endMatrixPair h v v := by
  let J := actualNativeSpatialJacobian Y x
  have eq : actualNativeCoframeVector J v=fderiv ℝ Y x v := by
    apply PiLp.ext
    intro i
    have H := actual_spatial_transfer_vector (actualNativeCoframeVector J) v
    rw [actual_native_coframe_vector_writes_matrix] at H
    exact congrFun (H.symm.trans (actual_spatial_transfer_vector (fderiv ℝ Y x) v)) i
  have W := actual_native_developing_coframe_local_isometry J h G v v
  rw [eq,actual_recovery_pair_unit_euclidean] at W
  exact W

theorem actual_recovery_unmarked_outer_development_from_same_original_metric
    (R L K C : ℝ) (R0 : 0<R) (L0 : 0≤L) (K0 : 0≤K) (C0 : 0≤C)
    (h : SpatialCov2) (Y : SpaceModel→SpaceModel)
    (hY : ContDiffOn ℝ 2 Y {y | R<‖y‖})
    (dev : ∀ y,R<‖y‖→(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=h y)
    (hd : ∀ y,R<‖y‖→IsUnit (h y).det)
    (diag : ∀ y,R<‖y‖→∀ j,h y j j≤L^2)
    (inv : ∀ y,R<‖y‖→∀ i j,|((h y)⁻¹) i j|≤K)
    (der : ∀ y,R<‖y‖→∀ i j k,
      |normCutSpatialPartial (fun z=>h z i j) y k|≤C*‖y‖^(-(5/2):ℝ))
    (hEnd : ∀ i j,Tendsto (fun s : ℝ=>h (s • endUnitAxis 0) i j) atTop
      (𝓝 ((1:SpinRealMatrix) i j))) :
    ∃ (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (B M : ℝ),0≤B ∧ 0≤M ∧
      ∀ y,4*R+2≤‖y‖→
        ‖fderiv ℝ Y y-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤B*‖y‖^(-(3/2):ℝ) ∧
        ‖Y y-A y‖≤M := by
  let U : Set SpaceModel := {y | R<‖y‖}
  let C' := (729/2)*L*K*C
  have O : IsOpen U := isOpen_lt continuous_const continuous_norm
  have C'p : 0≤C' := by unfold C'; positivity
  have Yd : ContDiffOn ℝ 1 (fderiv ℝ Y) U := hY.fderiv_of_isOpen O (by norm_num)
  have Hess (y : SpaceModel) (hy : R<‖y‖) : ‖fderiv ℝ (fderiv ℝ Y) y‖≤C'*‖y‖^(-(5/2):ℝ) := by
    have Y₂ : ContDiffAt ℝ 2 Y y := (hY y hy).contDiffAt (O.mem_nhds hy)
    have hg : ∀ᶠ z in 𝓝 y,(actualNativeSpatialJacobian Y z).transpose*actualNativeSpatialJacobian Y z=h z :=
      (O.eventually_mem hy).mono (fun z hz=>dev z hz)
    have Q := actual_recovery_unmarked_developing_Hessian_operator h Y y Y₂ hg (hd y hy)
      L K (C*‖y‖^(-(5/2):ℝ)) L0 K0 (by positivity) (diag y hy) (inv y hy) (der y hy)
    exact Q.trans_eq (by unfold C'; ring)
  obtain ⟨Linf,lim,tail⟩ := actual_recovery_common_cartesian_limit (fderiv ℝ Y) R C' R0 C'p Yd Hess
  have gram : ∀ᶠ s : ℝ in atTop,∀ v : SpaceModel,
      ‖fderiv ℝ Y (s • endUnitAxis 0) v‖^2=endMatrixPair (h (s • endUnitAxis 0)) v v := by
    filter_upwards [eventually_ge_atTop (R+1)] with s hs
    intro v
    let y := s • endUnitAxis (0:Ix3)
    have HP : R<‖y‖ := by
      change R<‖s • endUnitAxis (0:Ix3)‖
      rw [norm_smul,Real.norm_of_nonneg (by linarith),actual_recovery_end_axis_norm,mul_one]
      linarith
    exact actual_recovery_unmarked_Gram_reads_norm_on_true_vectors Y y (h y) (dev y HP) v
  obtain ⟨A,he⟩ := actual_recovery_true_orthogonal_cartesian_limit
    (fun s=>fderiv ℝ Y (s • endUnitAxis 0)) Linf (fun s=>h (s • endUnitAxis 0)) lim hEnd gram
  let B := 4*C'*(4:ℝ)^(5/2:ℝ)+(2/3)*C'
  have B0 : 0≤B := by unfold B; positivity
  have Ae : A.toContinuousLinearEquiv.toContinuousLinearMap=Linf := by
    apply ContinuousLinearMap.ext
    intro v
    exact he v
  let R' := 4*R+1
  have r' : 0<R' := by unfold R'; positivity
  have H' : ContDiffOn ℝ 1 Y {y | R'<‖y‖} := (hY.of_le (by norm_num)).mono
    (fun y hy=>by change R<‖y‖; change R'<‖y‖ at hy; unfold R' at hy; linarith)
  have Q' (y : SpaceModel) (hy : R'<‖y‖) : ‖fderiv ℝ Y y-Linf‖≤B*‖y‖^(-(3/2):ℝ) :=
    tail y hy.le
  obtain ⟨M,M0,err⟩ := actual_recovery_written_affine_error Y Linf R' B r' B0 H' Q'
  refine ⟨A,B,M,B0,M0,?_⟩
  intro y hy
  refine ⟨?_,?_⟩
  · rw [Ae]
    exact tail y (by linarith)
  · rw [he y]
    exact err y (by unfold R'; linarith)

#print axioms actual_recovery_unmarked_Gram_reads_norm_on_true_vectors
#print axioms actual_recovery_unmarked_outer_development_from_same_original_metric
end
end EMClassification.Tod3.Recovery
