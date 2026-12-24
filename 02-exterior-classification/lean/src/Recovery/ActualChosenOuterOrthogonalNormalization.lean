import integration_tod3.RecoveryActualOuterDevelopmentReceipt
import integration_tod3.SpinActualSpatialCoordinateConnectionBase

/-! Remove the free orthogonal matrix of the developing map by the
chosen physical end itself. The normalized derivative converges to the
identity in operator norm with the SAME bound, and its true Cartesian
Jacobian determinant is eventually positive in all directions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_recovery_inverse_end_isometry_preserves_normalization_errors
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (Y : SpaceModel→SpaceModel) (x : SpaceModel)
    (d : DifferentiableAt ℝ Y x) :
    let W := fun q=>A.symm (Y q)
    ‖W x-x‖=‖Y x-A x‖ ∧
      ‖fderiv ℝ W x-ContinuousLinearMap.id ℝ SpaceModel‖≤
        ‖fderiv ℝ Y x-A.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  intro W
  let P := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q := A.toContinuousLinearEquiv.toContinuousLinearMap
  have ev (v w : SpaceModel) : A.symm v-w=A.symm (v-A w) := by rw [map_sub,A.symm_apply_apply]
  have D : fderiv ℝ W x=P.comp (fderiv ℝ Y x) := (P.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  refine ⟨?_,?_⟩
  · change ‖A.symm (Y x)-x‖=_
    rw [ev,A.symm.norm_map]
  · rw [D]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖A.symm (fderiv ℝ Y x v)-v‖≤‖fderiv ℝ Y x-Q‖*‖v‖
    rw [ev,A.symm.norm_map]
    exact (fderiv ℝ Y x-Q).le_opNorm v

theorem actual_recovery_selected_end_normalized_cartesian_jacobian_positive
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (Y : SpaceModel→SpaceModel)
    (S B M : ℝ) (df : ∀ x,S≤‖x‖→DifferentiableAt ℝ Y x)
    (price : ∀ x,S≤‖x‖→
      ‖fderiv ℝ Y x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤B*‖x‖^(-(3/2):ℝ) ∧ ‖Y x-A x‖≤M) :
    let W := fun x=>A.symm (Y x)
    ∃ R,S≤R ∧ ∀ x,R≤‖x‖→0<(actualNativeSpatialJacobian W x).det ∧
      ‖fderiv ℝ W x-ContinuousLinearMap.id ℝ SpaceModel‖≤B*‖x‖^(-(3/2):ℝ) ∧ ‖W x-x‖≤M := by
  intro W
  let Id := ContinuousLinearMap.id ℝ SpaceModel
  have c : Continuous (fun L : SpaceModel→L[ℝ]SpaceModel=>L.det) := ContinuousLinearMap.continuous_det
  have pos : 0<Id.det := by change 0<LinearMap.det (LinearMap.id : SpaceModel→ₗ[ℝ]SpaceModel); simp
  have openPos : {L : SpaceModel→L[ℝ]SpaceModel | 0<L.det}∈𝓝 Id :=
    c.continuousAt.eventually (Ioi_mem_nhds pos)
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp openPos
  have t : Tendsto (fun s : ℝ=>B*s^(-(3/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul B
  obtain ⟨u,hu⟩ := eventually_atTop.mp (t.eventually (Iio_mem_nhds ep))
  refine ⟨max S u,le_max_left _ _,?_⟩
  intro x hx
  have H := (le_max_left S u).trans hx
  have Wp := actual_recovery_inverse_end_isometry_preserves_normalization_errors A Y x (df x H)
  have bound := Wp.2.trans (price x H).1
  have lt : ‖fderiv ℝ W x-Id‖<ε := bound.trans_lt (hu _ ((le_max_right S u).trans hx))
  have J := near (Metric.mem_ball.mpr (dist_eq_norm (fderiv ℝ W x) Id ▸ lt))
  change 0<(fderiv ℝ W x).det at J
  exact ⟨by unfold actualNativeSpatialJacobian; rwa [actual_spatial_transfer_det],bound,Wp.1.trans_le (price x H).2⟩

#print axioms actual_recovery_inverse_end_isometry_preserves_normalization_errors
#print axioms actual_recovery_selected_end_normalized_cartesian_jacobian_positive
end
end EMClassification.Tod3.Recovery
