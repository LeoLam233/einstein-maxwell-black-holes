import integration_tod3.RecoveryActualRoundConeCenter
import integration_tod3.RecoveryActualUnmarkedOuterDevelopmentFromSameGram
import integration_tod3.RecoveryActualFlatKillingAffine

/-! The center and the radial equation are consequences of the
original parallel unit logarithmic gradient, not extra end parameters.
The local center is computed by the same developing coordinate map
and its own unmarked metric Gram. No independent connection Hessian
or Euclidean polar labeling is postulated. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem kn_actual_same_development_produces_its_physical_cone_center_and_lapse_radius_on_connected_native_rooms
    (O:Set SpaceModel) (Oo:IsOpen O) (Oc:IsPreconnected O) (b:SpaceModel) (bx:b∈O)
    (h:SpatialCov2) (l:SpaceModel→ℝ) (Y:SpaceModel→SpaceModel)
    (pos:∀x∈O,0<l x) (ld:ContDiffOn ℝ 2 l O) (yc:ContDiffOn ℝ 2 Y O)
    (hd:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy:∀x∈O,∀i j,h x i j=h x j i)
    (hp:∀x∈O,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (h x) w)
    (unit:∀x∈O,(∑ j:Ix3,nativeSpinConformalLogDifferential l x j*actualRecoveryLogVector h l x j)=1)
    (par:∀x∈O,∀i k,actualRecoveryWrittenCovariant h (actualRecoveryLogVector h l) x i k=0)
    (gram:∀x∈O,(actualNativeSpatialJacobian Y x).transpose*actualNativeSpatialJacobian Y x=nativeSpinConformalMetric h l x) :
    let C:=actualRecoveryConeCenterVector Y (actualRecoveryLogVector h l)
    ∀x∈O,C x=C b ∧ dist (Y x) (C b)=l x := by
  intro C
  let W:=actualRecoveryLogVector h l
  let g:=nativeSpinConformalMetric h l
  have lD (x:SpaceModel) (hx:x∈O):DifferentiableAt ℝ l x:=((ld x hx).contDiffAt (Oo.mem_nhds hx)).differentiableAt (by norm_num)
  have hD (x:SpaceModel) (hx:x∈O) (i j:Ix3):DifferentiableAt ℝ (fun z=>h z i j) x:=
    (((hd i j) x hx).contDiffAt (Oo.mem_nhds hx)).differentiableAt (by norm_num)
  have yC (x:SpaceModel) (hx:x∈O):ContDiffAt ℝ 2 Y x:=(yc x hx).contDiffAt (Oo.mem_nhds hx)
  have gunit (x:SpaceModel) (hx:x∈O):IsUnit (g x).det:=actual_native_spin_h_det_unit _ (fun i j=>by
    change (l x)^2*h x i j=(l x)^2*h x j i;rw [sy x hx i j])
    (actual_native_spin_conformal_metric_positive (h x) (l x) (pos x hx) (hp x hx))
  have wD (x:SpaceModel) (hx:x∈O) (j:Ix3):DifferentiableAt ℝ (fun y=>W y j) x:=by
    have inv (a k:Ix3):DifferentiableAt ℝ (fun y=>(h y)⁻¹ a k) x:=
      ((actualMatrix_inverse_coefficient_contDiffOn O h
        (fun i j=>(hd i j)) (fun y hy=>isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit _ (sy y hy) (hp y hy))) a k).contDiffAt
        (Oo.mem_nhds hx)).differentiableAt (by norm_num)
    have e (a:Ix3):DifferentiableAt ℝ (fun y=>nativeSpinConformalLogDifferential l y a) x:=by
      change DifferentiableAt ℝ (fun y=>normCutSpatialPartial l y a/l y) x
      have r:DifferentiableAt ℝ (fun y=>normCutSpatialPartial l y a) x:=(actual_native_spatial_axis_partial_C2 l x ((ld x hx).contDiffAt (Oo.mem_nhds hx)) a).differentiableAt
      simpa only [div_eq_mul_inv] using r.fun_mul ((lD x hx).fun_inv (pos x hx).ne')
    exact DifferentiableAt.fun_sum (fun a (_:a∈Finset.univ)=>(inv j a).mul (e a))
  have reg (x:SpaceModel) (hx:x∈O) (a:Ix3):DifferentiableAt ℝ (fun y=>C y a) x:=by
    let L:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) a
    have yD: DifferentiableAt ℝ (fun y=>Y y a) x:=L.differentiableAt.comp x ((yC x hx).differentiableAt (by norm_num))
    have q (j:Ix3):DifferentiableAt ℝ (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x:=
      (L.comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j))).differentiableAt.comp x
        (((yC x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
    have same:(fun y=>C y a)=fun y=>Y y a-∑j:Ix3,fderiv ℝ Y y (endUnitAxis j) a*W y j:=
      funext (fun y=>actual_recovery_cone_center_vector_reads Y W y a)
    rw [same]
    exact yD.sub (DifferentiableAt.fun_sum (fun j (_:j∈Finset.univ)=>(q j).mul (wD x hx j)))
  have nz (x:SpaceModel) (hx:x∈O) (i a:Ix3):normCutSpatialPartial (fun y=>C y a) x i=0:=by
    apply actual_recovery_cone_center_vector_gradient_zero g Y W x (yC x hx) (wD x hx)
    · intro k s t
      have eq:=actual_recovery_unmarked_development_native_connection g Y x (yC x hx)
        ((Oo.eventually_mem hx).mono (fun y hy=>gram y hy)) (gunit x hx) s
      have z:=congrArg (fun T:SpinRealMatrix=>T k t) eq
      simpa only [actualNativeSpinPartialMatrix,actualNativeSpatialJacobian,actual_spatial_transfer_axis,Matrix.mul_apply] using z
    · exact actual_recovery_cone_same_unit_parallel_field h l x (pos x hx) (lD x hx) (hD x hx)
        (sy x hx) (hp x hx) (unit x hx) (par x hx)
  have const (x:SpaceModel) (hx:x∈O):C x=C b:=by
    apply PiLp.ext
    intro a
    exact Oo.is_const_of_fderiv_eq_zero Oc (fun y hy=>(reg y hy a).differentiableWithinAt)
      (fun y hy=>actual_recovery_linear_map_zero_on_three_axes _ (fun i=>nz y hy i a)) hx bx
  intro x hx
  refine ⟨const x hx,?_⟩
  have iv:(h x).mulVec (W x)=nativeSpinConformalLogDifferential l x:=by
    change (h x).mulVec (((h x)⁻¹).mulVec _)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ (sy x hx) (hp x hx)),Matrix.one_mulVec]
  let v:SpaceModel:=WithLp.toLp 2 (W x)
  have pair:endMatrixPair (g x) v v=(l x)^2:=by
    rw [←mul_one ((l x)^2),←unit x hx]
    change (∑ i:Ix3,∑j:Ix3,(_)*(v i)*(v j))=_
    rw [←iv]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((l x)^2*h x i j)*W x i*W x j=(l x)^2*(h x i j*W x j*W x i)
    ring
  have sz:‖fderiv ℝ Y x v‖^2=(l x)^2:= (actual_recovery_unmarked_Gram_reads_norm_on_true_vectors Y x _ (gram x hx) v).trans pair
  rw [←const x hx,dist_eq_norm]
  change ‖Y x-(Y x-fderiv ℝ Y x v)‖=l x
  rw [sub_sub_cancel]
  nlinarith only [sz,(pos x hx),norm_nonneg (fderiv ℝ Y x v)]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_same_development_produces_its_physical_cone_center_and_lapse_radius_on_connected_native_rooms
