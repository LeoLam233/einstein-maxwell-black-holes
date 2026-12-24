import integration_tod3.RecoveryActualDevelopingHessianOperator
import integration_tod3.RecoveryActualOuterLinearLimit
import integration_tod3.RecoveryActualOuterAffineBound
import integration_tod3.RecoveryActualOuterOrthogonalLimit

/-! The manuscript's quantitative outer development at one genuine
Cartesian end: the exact second derivative, one orthogonal limit
of the same derivative, its r^-3/2 rate, and bounded affine error.
The only estimate input is the true outer first metric jet. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_outer_development_from_original_metric_first_jet
    (R L K C : ℝ) (R0 : 0<R) (L0 : 0≤L) (K0 : 0≤K) (C0 : 0≤C)
    (h : SpatialCov2) (z : SpaceModel→Spin) (Y : SpaceModel→SpaceModel)
    (hY : ContDiffOn ℝ 2 Y {y | R<‖y‖})
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) {y | R<‖y‖})
    (S : ∀ y,R<‖y‖→∀ i j,h y i j=h y j i)
    (P : ∀ y,R<‖y‖→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) {y | R<‖y‖})
    (unit : ∀ y,R<‖y‖→sqSpin (z y)=1)
    (par : ∀ y,R<‖y‖→∀ i,actualNativeSpinCov h i z y=0)
    (dev : ∀ y,R<‖y‖→HasFDerivAt Y
      (actualNativeCoframeVector (actualNativeParallelSpinCoframe h z y)) y)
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
    have Q := actual_recovery_developing_Hessian_operator_price U O h z Y H S P Z par dev
      y hy Y₂ (unit y hy) L K (C*‖y‖^(-(5/2):ℝ)) L0 K0 (by positivity) (diag y hy) (inv y hy) (der y hy)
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
    have Q := (actual_native_parallel_spin_coframe_metric_and_orientation h z y
      (S y HP) (P y HP) (unit y HP)).1
    have J := actual_native_developing_coframe_local_isometry _ (h y) Q v v
    rw [actual_recovery_pair_unit_euclidean,←(dev y HP).fderiv] at J
    exact J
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

#print axioms actual_outer_development_from_original_metric_first_jet
end
end EMClassification.Tod3.Recovery
