import TOD2_FORWARD_KN_ACTUAL_NONFLAT_SOURCE_AND_TARGET_GRAM_LIMITS_RECOVER_ONE_ORTHOGONAL_END_FRAME_M21
import TOD2_FORWARD_KN_ACTUAL_FAR_OPTICAL_TARGET_GIVES_UNIFORM_METRIC_INVERSE_AND_TRUE_CARTESIAN_CONNECTION_ROOM_M21
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_SOURCE_ADM_OPTICAL_GRAM_HAS_ITS_INTRINSIC_INVERSE_AND_DERIVATIVE_PRICES_M20
import TOD2_FORWARD_KN_ACTUAL_CLOSE_OPTICAL_METRIC_CONTROLS_JACOBIAN_WITHOUT_PREASSUMING_A_FRAME_BOUND_M19

/-! The linear radial escape, the true nonflat physical pullback, and the
same original ADM receipt imply a single orthogonal development at
infinity. No independent E^3 frame, pointwise derivative price or affine
registration is assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry RestHarmonic KNConverse
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

theorem kn_actual_positive_linear_radius_transfers_all_inverse_power_prices
    (s r c A:ℝ) (n:ℕ) (c0:0<c) (r0:0<r) (A0:0≤A) (lin:c*r≤s) :
    A/s^n≤(A/c^n)*r^(-(n:ℝ)) := by
  have q:0<c*r:=mul_pos c0 r0
  refine (div_le_div_of_nonneg_left A0 (pow_pos q _) (pow_le_pow_left₀ q.le lin n)).trans_eq ?_
  rw [Real.rpow_neg r0.le,Real.rpow_natCast,mul_pow]
  ring

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_ADM_source_and_true_KN_target_already_force_the_original_asymptotic_isometry
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:Parameters) (Y:SpaceModel→SpaceModel) (R₀ c:ℝ) (c0:0<c)
    (Ys:ContDiffOn ℝ 2 Y {y|R₀<‖y‖})
    (fromPhys:∀y,R₀<‖y‖→c*‖y‖≤‖Y y‖ ∧
      actualNativeSpatialMetricPull (knActualCartesianOpticalOrbitMetric P) Y y=actualRecoveryOriginalOrbitGamma D y) :
    ∃(A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (S B N:ℝ),0≤B ∧ 0≤N ∧ ∀x,S≤‖x‖→
      0<(actualNativeSpatialJacobian (fun y=>A.symm (Y y)) x).det ∧
      ‖fderiv ℝ (fun y=>A.symm (Y y)) x-ContinuousLinearMap.id ℝ SpaceModel‖≤B*‖x‖^(-(3/2):ℝ) ∧
      ‖A.symm (Y x)-x‖≤N := by
  let b:=knActualCartesianOpticalOrbitMetric P
  let h:=actualRecoveryOriginalOrbitGamma D
  obtain ⟨Z,Z1,C,C0,K',K0',target⟩:=kn_actual_far_optical_target_has_uniform_invertibility_and_first_two_physical_prices P
  obtain ⟨W,W₀,W1,L,L0,K,K0,B,B0,ray,source⟩:=kn_actual_raw_source_ADM_optical_metric_and_its_connection_have_uniform_far_prices H τ D R₀
  let R:=max W (Z/c)
  have Rw:W≤R:=le_max_left _ _
  have Rbase:R₀≤R:=W₀.trans Rw
  have R1:1≤R:=W1.trans Rw
  have R0:0<R:=zero_lt_one.trans_le R1
  have access (y:SpaceModel) (hy:R<‖y‖):Z<‖Y y‖:=by
    have a:Z/c<‖y‖:=(le_max_right _ _).trans_lt hy
    exact (lt_of_lt_of_le ((div_lt_iff₀ c0).mp a) (by simpa only [mul_comm] using (fromPhys y (Rbase.trans_lt hy)).1))
  let E:=(729/2)*(2*L)*K*B+(2187/2)*(2*L)^2*K'*(C/c^3)
  have E0:0≤E:=by unfold E;positivity
  let U:Set SpaceModel:={y|R<‖y‖}
  have O:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have yc:ContDiffOn ℝ 2 Y U:=Ys.mono fun _ hz=>Rbase.trans_lt hz
  have Hess (y:SpaceModel) (hy:R<‖y‖):‖fderiv ℝ (fderiv ℝ Y) y‖≤E*‖y‖^(-(5/2):ℝ):=by
    have yp:0<‖y‖:=R0.trans hy
    have ys:=source y (Rw.trans_lt hy)
    have yt:=target (Y y) (access y hy)
    have xy:=fromPhys y (Rbase.trans_lt hy)
    have gd:=kn_actual_original_and_target_optical_grams_bound_the_true_spatial_Jacobian_entries
      (actualNativeSpatialJacobian Y y) (b (Y y)) (h y) xy.2 (fun i j=>(yt.2 i j).2.1) L L0 ys.2.1
    have d:ContDiffAt ℝ 2 Y y:=(yc y hy).contDiffAt (O.mem_nhds hy)
    have g:actualNativeSpatialMetricPull b Y=ᶠ[𝓝 y] h:=(O.eventually_mem hy).mono (fun z hZ=>(fromPhys z (Rbase.trans_lt hZ)).2)
    have row (i j k:Ix3):|normCutSpatialPartial (fun z=>b z i j) (Y y) k|≤(C/c^3)*‖y‖^(-(5/2):ℝ):=by
      have native:=((yt.2 i j).2.2.2.2 k).trans (kn_actual_positive_linear_radius_transfers_all_inverse_power_prices ‖Y y‖ ‖y‖ c C 3 c0 yp C0.le xy.1)
      exact native.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (R1.trans hy.le) (by norm_num : -((3:ℕ):ℝ)≤-(5/2:ℝ))) (by positivity))
    have est:=actual_nonflat_development_Hessian_has_quantitative_source_plus_target_connection_price h b Y y d g ys.1 yt.1
      (Eventually.of_forall (kn_actual_full_written_optical_metric_is_symmetric P)) (fun i j=>(yt.2 i j).2.2.2.1)
      (2*L) K (B*‖y‖^(-(5/2):ℝ)) K' ((C/c^3)*‖y‖^(-(5/2):ℝ)) (by positivity) K0 (by positivity) K0' (by positivity)
      gd ys.2.2.1 (fun i j=>(yt.2 i j).1) ys.2.2.2 row
    exact est.trans_eq (by unfold E;ring)
  have tq (i j:Ix3):Tendsto (fun t:ℝ=>b (Y (t • endUnitAxis 0)) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)):=by
    have van:Tendsto (fun t:ℝ=>(C/c^2)*t^(-(2:ℝ))) atTop (𝓝 0):=by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<2)).const_mul (C/c^2)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ van
    filter_upwards [eventually_gt_atTop R] with t ht
    have t0:0<t:=R0.trans ht
    let y:=t • endUnitAxis (0:Ix3)
    have rad:‖y‖=t:=by rw [show y=t • endUnitAxis (0:Ix3) from rfl,norm_smul,Real.norm_of_nonneg t0.le,actual_recovery_end_axis_norm,mul_one]
    have hy:R<‖y‖:=rad.symm ▸ ht
    have bound:=((target (Y y) (access y hy)).2 i j).2.2.1
    rw [Matrix.sub_apply] at bound
    rw [Real.norm_eq_abs]
    exact bound.trans (rad ▸ kn_actual_positive_linear_radius_transfers_all_inverse_power_prices ‖Y y‖ ‖y‖ c C 2 c0 (R0.trans hy) C0.le (fromPhys y (Rbase.trans_lt hy)).1)
  obtain ⟨A,E',N,e0,n0,v⟩:=kn_actual_nonflat_original_development_has_a_single_orthogonal_frame_with_bounded_displacement R E R0 E0 h b Y yc Hess
    (fun y hy=>(fromPhys y (Rbase.trans_lt hy)).2) ray tq
  obtain ⟨S₁,_,w⟩:=actual_recovery_selected_end_normalized_cartesian_jacobian_positive A Y (4*R+2) E' N
    (fun x hx=>(yc.contDiffAt (O.mem_nhds (show R<‖x‖ by linarith only [R0,hx]))).differentiableAt (by norm_num)) v
  exact ⟨A,S₁,E',N,e0,n0,w⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_positive_linear_radius_transfers_all_inverse_power_prices
#print axioms EMClassification.Tod3.Recovery.kn_actual_ADM_source_and_true_KN_target_already_force_the_original_asymptotic_isometry
