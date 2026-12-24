import integration_tod3.RecoveryActualUnmarkedDevelopingHessianIsOriginalConnection

/-! General nonflat target version needed by KN. The old (target)
connection cannot be thrown away as in MP. The identity and constants
refer to the very same map and both genuine metric tensors. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_nonflat_optical_metric_pull_has_two_true_Christoffels_in_its_spatial_Hessian
    (h b:SpatialCov2) (Y:SpaceModel→SpaceModel) (x:SpaceModel)
    (ds:ContDiffAt ℝ 2 Y x)
    (pull:actualNativeSpatialMetricPull b Y=ᶠ[𝓝 x] h) (hd:IsUnit (h x).det)
    (bd:IsUnit (b (Y x)).det) (bs:∀ᶠ z in 𝓝 (Y x),(b z).transpose=b z)
    (diff:∀i j,DifferentiableAt ℝ (fun z=>b z i j) (Y x)) (i:Ix3) :
    let J:=actualNativeSpatialJacobian Y
    actualNativeSpinPartialMatrix J i x=J x*actualNativeSpinGamma h i x-
      actualNativeSpatialOldConnection Y b x i*J x := by
  intro J
  have detJ:IsUnit (J x).det:=by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have cmp:=congrArg Matrix.det pull.self_of_nhds
    change ((J x).transpose*b (Y x)*J x).det=(h x).det at cmp
    rw [Matrix.det_mul,zero,mul_zero] at cmp
    exact isUnit_iff_ne_zero.mp hd cmp.symm
  have g:=actual_native_spatial_Christoffel_chart_gauge b Y x ds detJ bd bs diff i
  rw [actual_native_spatial_Christoffel_germ pull i] at g
  change actualNativeSpinGamma h i x=(J x)⁻¹*actualNativeSpatialOldConnection Y b x i*J x+
    (J x)⁻¹*actualNativeSpinPartialMatrix J i x at g
  have t:=congrArg (fun W:SpinRealMatrix=>J x*W) g
  change J x*actualNativeSpinGamma h i x=J x*((J x)⁻¹*actualNativeSpatialOldConnection Y b x i*J x+
    (J x)⁻¹*actualNativeSpinPartialMatrix J i x) at t
  rw [Matrix.mul_add,←mul_assoc,←mul_assoc,←mul_assoc,Matrix.mul_nonsing_inv _ detJ,one_mul,one_mul] at t
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans t.symm))

theorem actual_uniform_absolute_component_price_of_true_three_matrix_product
    (A B:SpinRealMatrix) (a b:ℝ) (a0:0≤a)
    (ha:∀i j,|A i j|≤a) (hb:∀i j,|B i j|≤b) (i j:Ix3) :
    |(A*B) i j|≤3*a*b := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k:Ix3,a*b :=by
         apply Finset.sum_le_sum
         intro k _
         rw [abs_mul]
         exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) a0
       _ = _ :=by simp only [Fin.sum_univ_three];ring

theorem actual_nonflat_development_Hessian_has_quantitative_source_plus_target_connection_price
    (h b:SpatialCov2) (Y:SpaceModel→SpaceModel) (x:SpaceModel)
    (ds:ContDiffAt ℝ 2 Y x) (pull:actualNativeSpatialMetricPull b Y=ᶠ[𝓝 x] h)
    (hd:IsUnit (h x).det) (bd:IsUnit (b (Y x)).det)
    (bs:∀ᶠ z in 𝓝 (Y x),(b z).transpose=b z)
    (diff:∀i j,DifferentiableAt ℝ (fun z=>b z i j) (Y x))
    (L K B K' B':ℝ) (L0:0≤L) (K0:0≤K) (B0:0≤B) (K'0:0≤K') (B'0:0≤B')
    (entry:∀i j,|actualNativeSpatialJacobian Y x i j|≤L)
    (inv:∀i j,|((h x)⁻¹) i j|≤K) (inv':∀i j,|((b (Y x))⁻¹) i j|≤K')
    (der:∀i j k,|normCutSpatialPartial (fun z=>h z i j) x k|≤B)
    (der':∀i j k,|normCutSpatialPartial (fun z=>b z i j) (Y x) k|≤B') :
    ‖fderiv ℝ (fderiv ℝ Y) x‖≤(729/2)*L*K*B+(2187/2)*L^2*K'*B' := by
  let J:=actualNativeSpatialJacobian Y
  let D:=fderiv ℝ (fderiv ℝ Y) x
  let s:ℝ:=(9/2)*K*B
  let t:ℝ:=(9/2)*K'*B'
  let Q:=3*L*s+3*(3*L*t)*L
  have t0:0≤t:=by dsimp [t];positivity
  have q0:0≤Q:=by dsimp [Q,s,t];positivity
  have target (i a j:Ix3):|actualNativeSpatialOldConnection Y b x i a j|≤3*L*t:=by
    change |(∑k:Ix3,J x k i • actualNativeSpinGamma b k (Y x)) a j|≤_
    simp only [Fin.sum_univ_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have w (k:Ix3):|J x k i*actualNativeSpinGamma b k (Y x) a j|≤L*t:=by
      rw [abs_mul]
      exact mul_le_mul (entry k i) (norm_original_true_spatial_Christoffel_price b (Y x) K' B' K'0 B'0 inv' der' a k j) (abs_nonneg _) L0
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith only [w 0,w 1,w 2]))
  have line (i j:Ix3):‖D (endUnitAxis i) (endUnitAxis j)‖≤3*Q:=by
    apply actual_recovery_cartesian_bound_from_coordinate_slots _ Q q0
    intro a
    change |(fderiv ℝ (fderiv ℝ Y) x (endUnitAxis i) (endUnitAxis j)) a|≤Q
    rw [actual_recovery_cartesian_Hessian_slot Y x ds a i j]
    have eq:(fun y=>fderiv ℝ Y y (endUnitAxis j) a)=(fun y=>J y a j):=
      funext (fun y=>(actual_spatial_transfer_axis (fderiv ℝ Y y) a j).symm)
    rw [eq]
    change |actualNativeSpinPartialMatrix J i x a j|≤Q
    rw [actual_nonflat_optical_metric_pull_has_two_true_Christoffels_in_its_spatial_Hessian h b Y x ds pull hd bd bs diff i,Matrix.sub_apply]
    have src:=actual_uniform_absolute_component_price_of_true_three_matrix_product (J x) (actualNativeSpinGamma h i x) L s L0 entry
      (fun a j=>norm_original_true_spatial_Christoffel_price h x K B K0 B0 inv der a i j) a j
    have dst:=actual_uniform_absolute_component_price_of_true_three_matrix_product (actualNativeSpatialOldConnection Y b x i) (J x)
      (3*L*t) L (by positivity) (target i) entry a j
    exact (abs_sub _ _).trans (add_le_add src dst)
  have col (i:Ix3):‖D (endUnitAxis i)‖≤3*(3*Q):=actual_recovery_operator_bound_from_axes _ _ (by positivity) (line i)
  have final₀:‖D‖≤3*(3*(3*Q)):=actual_recovery_operator_bound_from_axes _ _ (by positivity) col
  refine final₀.trans_eq ?_
  dsimp [Q,s,t]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.actual_nonflat_optical_metric_pull_has_two_true_Christoffels_in_its_spatial_Hessian
#print axioms EMClassification.Tod3.Recovery.actual_nonflat_development_Hessian_has_quantitative_source_plus_target_connection_price
