import integration_tod3.SpinActualSpatialCoordinateConnection
import integration_tod3.SpinActualMarkedPhysicalFibre

/-! The skew connection in the same marked orthonormal frame as
the physical spin fibre. Its overlap identity follows by
differentiating the actual marked coframe relation, not by picking
an auxiliary connection in either written chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

def actualNativeMarkedFrameConnection (h : SpatialCov2) (P : SpaceModel→SpinRealMatrix)
    (i : Ix3) (x : SpaceModel) : SpinRealMatrix :=
  actualSpinFrameConnectionMatrix (P x) (P x)⁻¹ (actualNativeSpinGamma h i x)
    (actualNativeSpinPartialMatrix P i x)

theorem actual_native_marked_frame_connection_is_skew
    (h : SpatialCov2) (P : SpaceModel→SpinRealMatrix) (x : SpaceModel) (i : Ix3)
    (hd : IsUnit (h x).det) (hp : IsUnit (P x).det)
    (diff : ∀ a b,DifferentiableAt ℝ (fun y=>P y a b) x)
    (met : (fun y=>(P y).transpose*P y)=ᶠ[𝓝 x] h) :
    (actualNativeMarkedFrameConnection h P i x).transpose+actualNativeMarkedFrameConnection h P i x=0 := by
  have sym : ∀ᶠ y in 𝓝 x,(h y).transpose=h y := met.mono (fun y hy=>by
    rw [←hy,Matrix.transpose_mul,Matrix.transpose_transpose])
  have dmet := actual_native_spin_PartialMatrix_germ met i
  rw [actual_native_spin_PartialMatrix_mul (fun y=>(P y).transpose) P i x (fun a b=>diff b a) diff,
    actual_native_spin_PartialMatrix_transpose P i x] at dmet
  exact actual_frame_connection_skew_from_metric (P x) (P x)⁻¹ (actualNativeSpinGamma h i x)
    (actualNativeSpinPartialMatrix P i x) (h x) (actualNativeSpinMetricPartial h i x)
    met.self_of_nhds (Matrix.mul_nonsing_inv _ hp) dmet (actual_native_spin_metric_compatible h i x hd sym).symm

theorem actual_native_marked_frame_change_algebra
    (P Pi Q Qi J R Γ C dP dQ dJ dR : SpinRealMatrix)
    (pI : P*Pi=1) (qI : Qi*Q=1)
    (same : Q*J=R*P) (gauge : J*Γ=C*J+dJ)
    (dsame : dQ*J+Q*dJ=dR*P+R*dP) :
    ((Q*C-dQ)*Qi)*R=R*((P*Γ-dP)*Pi)-dR := by
  have K : Qi*R=J*Pi := by
    calc
      _=Qi*(R*(P*Pi)) := by rw [pI,Matrix.mul_one]
      _=Qi*((R*P)*Pi) := by noncomm_ring
      _=(Qi*Q)*J*Pi := by rw [←same]; noncomm_ring
      _=J*Pi := by rw [qI,Matrix.one_mul]
  calc
    _=(Q*C-dQ)*J*Pi := by rw [Matrix.mul_assoc _ Qi R,K,Matrix.mul_assoc]
    _=(Q*(C*J+dJ)-(dQ*J+Q*dJ))*Pi := by noncomm_ring
    _=(R*(P*Γ)-(dR*P+R*dP))*Pi := by rw [←gauge,dsame,←Matrix.mul_assoc Q J,same,Matrix.mul_assoc]
    _=R*((P*Γ-dP)*Pi)-dR*(P*Pi) := by noncomm_ring
    _=_ := by rw [pI,Matrix.mul_one]

theorem actual_native_marked_connection_pull_sums
    (h : SpatialCov2) (Q : SpaceModel→SpinRealMatrix) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (i : Ix3) (fd : DifferentiableAt ℝ f x) (qd : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) (f x)) :
    (Q (f x)*actualNativeSpatialOldConnection f h x i-actualNativeSpinPartialMatrix (Q ∘ f) i x)*
        (Q (f x))⁻¹=
      ∑ a,actualNativeSpatialJacobian f x a i • actualNativeMarkedFrameConnection h Q a (f x) := by
  rw [actual_native_spatial_matrix_partial_comp f Q x i fd qd]
  unfold actualNativeSpatialOldConnection actualNativeMarkedFrameConnection actualSpinFrameConnectionMatrix
  rw [Matrix.mul_sum,←Finset.sum_sub_distrib,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_smul,←smul_sub,Matrix.smul_mul]

theorem actual_native_marked_frame_overlap_transport
    (hp hq : SpatialCov2) (P Q R : SpaceModel→SpinRealMatrix) (f : SpaceModel→SpaceModel)
    (x : SpaceModel) (i : Ix3)
    (fd : ContDiffAt ℝ 2 f x)
    (Jd : IsUnit (actualNativeSpatialJacobian f x).det) (Pd : IsUnit (P x).det) (Qd : IsUnit (Q (f x)).det)
    (p : ∀ a b,DifferentiableAt ℝ (fun y=>P y a b) x)
    (q : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) (f x))
    (r : ∀ a b,DifferentiableAt ℝ (fun y=>R y a b) x)
    (met : (fun y=>Q (f y)*actualNativeSpatialJacobian f y)=ᶠ[𝓝 x](fun y=>R y*P y))
    (coord : actualNativeSpinGamma hp i x=
      actualSpatialConnectionGauge (actualNativeSpatialJacobian f x) (actualNativeSpatialJacobian f x)⁻¹
        (actualNativeSpatialOldConnection f hq x i) (actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) i x)) :
    (∑ a,actualNativeSpatialJacobian f x a i • actualNativeMarkedFrameConnection hq Q a (f x))*R x=
      R x*actualNativeMarkedFrameConnection hp P i x-actualNativeSpinPartialMatrix R i x := by
  let J := actualNativeSpatialJacobian f
  let C := actualNativeSpatialOldConnection f hq x i
  let U := actualNativeSpinPartialMatrix J i x
  let Γ := actualNativeSpinGamma hp i x
  have Jreg := (actual_native_spatial_jacobian_has_real_Hessian f x fd).1
  have d (a b : Ix3) : DifferentiableAt ℝ (fun y=>(Q ∘ f) y a b) x :=
    (q a b).comp x (fd.differentiableAt (by decide))
  have M := actual_native_spin_PartialMatrix_germ met i
  change actualNativeSpinPartialMatrix (fun y=>(Q ∘ f) y*J y) i x=
    actualNativeSpinPartialMatrix (fun y=>R y*P y) i x at M
  rw [actual_native_spin_PartialMatrix_mul (Q ∘ f) J i x d Jreg,
    actual_native_spin_PartialMatrix_mul R P i x r p] at M
  have H : J x*Γ=C*J x+U := by
    change J x*actualNativeSpinGamma hp i x=_
    rw [coord]
    change J x*((J x)⁻¹*C*J x+(J x)⁻¹*U)=_
    calc
      _=(J x*(J x)⁻¹)*(C*J x+U) := by noncomm_ring
      _=_ := by rw [Matrix.mul_nonsing_inv _ Jd,Matrix.one_mul]
  rw [←actual_native_marked_connection_pull_sums hq Q f x i (fd.differentiableAt (by decide)) q]
  exact actual_native_marked_frame_change_algebra (P x) (P x)⁻¹ (Q (f x)) (Q (f x))⁻¹
    (J x) (R x) Γ C (actualNativeSpinPartialMatrix P i x) (actualNativeSpinPartialMatrix (Q ∘ f) i x)
    U (actualNativeSpinPartialMatrix R i x) (Matrix.mul_nonsing_inv _ Pd)
    (Matrix.nonsing_inv_mul _ Qd) met.self_of_nhds H M

#print axioms actual_native_marked_frame_connection_is_skew
#print axioms actual_native_marked_connection_pull_sums
#print axioms actual_native_marked_frame_overlap_transport
end
end EMClassification.Tod3.SpinClifford