import TOD2_NORM_GAUSS_PULL_R5

/-! C30R L2220–2254: the derivative of a stationary normal
multiplier is zero when the genuine original connection is
preserved under its period map. This is derived by the actual
normal covariant derivative, not a scalar invariance postulate. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_normal_pull_covariant_smul
    (g:Cov2) (b L:Y→SpaceTimeModel) (a:Y→ℝ) (y u:Y)
    (aD:DifferentiableAt ℝ a y) (lD:DifferentiableAt ℝ L y) :
    normCutPullNabla g b (fun z=>a z • L z) y u=
      (fderiv ℝ a y u) • L y+a y • normCutPullNabla g b L y u := by
  have h := aD.hasFDerivAt.smul lD.hasFDerivAt
  change HasFDerivAt (fun z=>a z • L z) _ y at h
  unfold normCutPullNabla
  rw [h.fderiv,map_smul,smul_add]
  change (a y • fderiv ℝ L y u+(fderiv ℝ a y u) • L y)+
      a y • chartGamma g (b y) (fderiv ℝ b y u) (L y)=_
  abel

theorem original_actual_invariant_connection_kills_multiplier_derivative
    (g:Cov2) (b L:Y→SpaceTimeModel) (a:Y→ℝ) (y u:Y)
    (J:SpaceTimeModel→L[ℝ]SpaceTimeModel) (η:ℝ)
    (aD:DifferentiableAt ℝ a y) (lD:DifferentiableAt ℝ L y)
    (n:L y≠0) (norm:J (L y)=a y • L y)
    (conn:normCutPullNabla g b L y u=η • L y)
    (natural:normCutPullNabla g b (fun z=>a z • L z) y u=J (normCutPullNabla g b L y u)) :
    fderiv ℝ a y u=0 := by
  rw [original_normal_pull_covariant_smul g b L a y u aD lD,conn,map_smul,norm,
    smul_smul,smul_smul,mul_comm η (a y)] at natural
  have zero : (fderiv ℝ a y u) • L y=0 := by
    apply add_right_cancel (b:=(a y*η) • L y)
    simpa only [zero_add] using natural
  exact (smul_eq_zero.mp zero).resolve_right n

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_normal_pull_covariant_smul
#print axioms EMClassification.WedgeEdge.original_actual_invariant_connection_kills_multiplier_derivative
