import TOD2_FORWARD_MP_ACTUAL_FOUR_DIMENSIONAL_ORTHOGONAL_COVARIANCE_OF_PHYSICAL_G_AND_F_M1
import TOD2_FORWARD_MP_ACTUAL_CANONICAL_DUAL_ROTATES_SIGNED_CARTESIAN_PENCIL_M9

/-! The full MP model marking may reverse the orientation.  Hodge's
sign is determined by the actual four-Jacobian of the same change;
the electric field is unchanged, while the angular charge parameter
changes sign precisely in the reflected component. -/
namespace EMClassification.MPCenters
open Set Function Topology GeodesicPath Tod3.ChartCovariance Tod3.Recovery Tod4
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualOrthogonalRemarkAngle (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (θ:ℝ):ℝ:=
  if 0<(fluxTransferMatrix (mpActualRelabelSpaceTime A)).det then θ else -θ

theorem mp_actual_negative_determinant_of_the_same_static_matrix (P:MPCenters k) (z:E) :
    (P.actualMPFullNativeMetric z).det<0 := by
  let h:=P.actualMPFullNativeH z
  have pos:0<h:=P.actualMPAmbientH_pos _
  have eq:(mpStaticNativeMetric h).det= -(h^2)^2:=by
    simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
    field_simp [pos.ne']
  change (mpStaticNativeMetric h).det<0
  rw [eq]
  exact neg_lt_zero.mpr (sq_pos_of_pos (sq_pos_of_pos pos))

theorem mp_actual_dual_orientation_scalar_scales_the_exact_same_matrix
    (g F:FourMatrix) (s:ℝ):physicalPointDual g F s=s • physicalPointDual g F 1:=by
  ext i j
  have l:=physicalPointDual_eq_coord (fun _:E=>g) (fun _:E=>F) (0:E) s i j
  have r:=physicalPointDual_eq_coord (fun _:E=>g) (fun _:E=>F) (0:E) 1 i j
  simp only [one_mul] at r
  exact l.trans (congrArg (fun a:ℝ=>s*a) r.symm)

theorem mp_actual_signed_orthogonal_remarking_pulls_the_true_dyonic_field_back
    (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (θ:ℝ) (z:E) (Z:z∈MPregion P) :
    let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
    let T:=mpActualRelabelSpaceTime A
    let J:=fluxTransferMatrix T
    let θ':=mpActualOrthogonalRemarkAngle A θ
    P.actualMPMarkedPencil (Real.cos θ) (Real.sin θ) z=
      J.transpose*Q.actualMPMarkedPencil (Real.cos θ') (Real.sin θ') (T z)*J := by
  intro Q T J θ'
  let G:=P.actualMPFullNativeMetric z
  let F:=P.actualMPFullNativeFaraday z
  let G₀:=Q.actualMPFullNativeMetric (T z)
  let F₀:=Q.actualMPFullNativeFaraday (T z)
  obtain ⟨g,f⟩:=P.mp_actual_orthogonal_time_preserving_change_pulls_both_native_matrices_back A z Z
  have Gneg:G.det<0:=P.mp_actual_negative_determinant_of_the_same_static_matrix z
  have Gneg':G₀.det<0:=Q.mp_actual_negative_determinant_of_the_same_static_matrix (T z)
  have nonzero:J.det≠0:=by
    intro e
    have w:=congrArg Matrix.det g
    change G.det=(J.transpose*G₀*J).det at w
    rw [Matrix.det_mul,e,mul_zero] at w
    exact Gneg.ne w
  let s:ℝ:=if 0<J.det then 1 else -1
  have sign:s=1∨s= -1:=by by_cases d:0<J.det <;> simp [s,d]
  have ds:0<s*1*J.det:=by
    by_cases d:0<J.det
    · simp [s,d]
    · have h:J.det<0:=lt_of_le_of_ne (le_of_not_gt d) nonzero
      simpa [s,d] using neg_pos.mpr h
  have star:=physicalPointDual_covariant G₀ G F₀ F J s 1 sign (Or.inl rfl) Gneg' Gneg g f ds
  rw [mp_actual_dual_orientation_scalar_scales_the_exact_same_matrix] at star
  change Real.cos θ • F+Real.sin θ • physicalPointDual G F 1 =
    J.transpose*(Real.cos θ' • F₀+Real.sin θ' • physicalPointDual G₀ F₀ 1)*J
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    ←f,←star]
  by_cases pos:0<J.det
  · have a:θ'=θ:=ite_eq_left pos
    have u:s=1:=ite_eq_left pos
    rw [a,u,one_smul]
  · have a:θ'= -θ:=ite_eq_right pos
    have u:s= -1:=ite_eq_right pos
    rw [a,u,Real.cos_neg,Real.sin_neg]
    simp [F]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_negative_determinant_of_the_same_static_matrix
#print axioms EMClassification.MPCenters.mp_actual_signed_orthogonal_remarking_pulls_the_true_dyonic_field_back
