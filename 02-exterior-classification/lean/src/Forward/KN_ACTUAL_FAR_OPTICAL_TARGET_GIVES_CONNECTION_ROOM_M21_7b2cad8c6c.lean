import TOD2_FORWARD_KN_ACTUAL_OPTICAL_ORBIT_METRIC_AND_ALL_DERIVATIVES_HAVE_UNIFORM_SECOND_ORDER_DECAY_M18
import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment

/-! Uniformly in actual Cartesian directions, the KN optical metric is
smooth, invertible, close to I and has first derivative O(r^-3).
This is the target, not a second decay assumption on the source. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric ConverseGlue Tod3.Recovery Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem kn_actual_full_written_optical_metric_is_symmetric (P:Parameters) (x:SpaceModel):
    (knActualCartesianOpticalOrbitMetric P x).transpose=knActualCartesianOpticalOrbitMetric P x := by
  ext i j
  let q:=‖x‖⁻¹
  let n:=WithLp.ofLp (originalActualEuclideanDirection x)
  let g:=knActualCompactMetricSlots P q n
  have S:g j.succ i.succ=g i.succ j.succ:=by
    simp [g,knActualCompactMetricSlots,knActualShiftedCompactSpatialLinear,eq_comm,mul_comm]
  change g 0 j.succ*g 0 i.succ-g 0 0*g j.succ i.succ=g 0 i.succ*g 0 j.succ-g 0 0*g i.succ j.succ
  rw [S,mul_comm (g 0 j.succ)]

theorem kn_actual_far_optical_target_has_uniform_invertibility_and_first_two_physical_prices
    (P:Parameters) :
    let b:=knActualCartesianOpticalOrbitMetric P
    ∃R≥1,∃C>0,∃K≥0,∀x:SpaceModel,R<‖x‖→
      IsUnit (b x).det ∧ ∀i j:Ix3,|((b x)⁻¹) i j|≤K ∧ |(b x-1) i j|≤1/18 ∧
        |(b x-1) i j|≤C/‖x‖^2 ∧ DifferentiableAt ℝ (fun z=>b z i j) x ∧
        ∀k:Ix3,|normCutSpatialPartial (fun z=>b z i j) x k|≤C/‖x‖^3 := by
  intro b
  obtain ⟨R₀,R₁,bound⟩:=kn_actual_same_optical_orbit_metric_has_all_uniform_second_order_remainder_jets P
  choose c c0 price using bound
  let C:=1+∑i:Ix3,∑j:Ix3,(c 0 i j+c 1 i j)
  have cc (i j:Ix3):0≤c 0 i j+c 1 i j:=add_nonneg (c0 0 i j).le (c0 1 i j).le
  have nc (i:Ix3):0≤∑j:Ix3,(c 0 i j+c 1 i j):=Finset.sum_nonneg (fun j _=>cc i j)
  have C0:0<C:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>nc i))
  have ct (i j:Ix3):c 0 i j+c 1 i j≤C:=by
    have r: c 0 i j+c 1 i j≤∑t:Ix3,(c 0 i t+c 1 i t):=Finset.single_le_sum (f:=fun t:Ix3=>c 0 i t+c 1 i t) (fun t _=>cc i t) (Finset.mem_univ j)
    have s: (∑t:Ix3,(c 0 i t+c 1 i t))≤∑s:Ix3,∑t:Ix3,(c 0 s t+c 1 s t):=Finset.single_le_sum (f:=fun s:Ix3=>∑t:Ix3,(c 0 s t+c 1 s t)) (fun s _=>nc s) (Finset.mem_univ i)
    unfold C
    linarith only [r,s]
  obtain ⟨δ,δ0,K,K0,room⟩:=actual_recovery_positive_metric_matrix_room_at_identity
  let η:=min δ (1/18)
  have η0:0<η:=lt_min δ0 (by norm_num)
  obtain ⟨O,ε,ε0,profile⟩:=kn_actual_same_BL_compact_profile_has_genuine_far_room P
  let R:=max R₀ (max ε⁻¹ (C/η))
  have r1:1≤R:=R₁.trans (le_max_left _ _)
  have re:ε⁻¹≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have rc:C/η≤R:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,r1,C,C0,K,K0,?_⟩
  intro x X
  have ge:1≤‖x‖:=r1.trans X.le
  have xp:0<‖x‖:=zero_lt_one.trans_le ge
  have r:R₀<‖x‖:=(le_max_left _ _).trans_lt X
  have ηc:C/‖x‖^2≤η:=by
    rw [div_le_iff₀ (pow_pos xp 2)]
    have a:= (div_le_iff₀ η0).mp (rc.trans X.le)
    have b':‖x‖≤‖x‖^2:=by nlinarith only [ge,mul_nonneg (sub_nonneg.mpr ge) xp.le]
    nlinarith only [a,mul_le_mul_of_nonneg_left b' η0.le]
  have val (i j:Ix3):|(b x-1) i j|≤C/‖x‖^2:=by
    have z:=price 0 i j x r
    simp only [norm_iteratedFDeriv_zero,knActualOrbitRestResidual,Real.norm_eq_abs,Nat.zero_add] at z
    change |b x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤_
    rw [Matrix.one_apply]
    exact z.trans (div_le_div_of_nonneg_right (by linarith only [ct i j,(c0 1 i j).le]) (sq_nonneg _))
  have nr:‖b x-1‖≤δ:=(Matrix.norm_le_iff δ0.le).mpr (fun i j=>by
    simpa only [Real.norm_eq_abs] using ((val i j).trans (ηc.trans (min_le_left _ _))))
  have fit:originalActualRadiusDirection x∈knActualFarProfileRoom P:=by
    apply profile
    have q:‖x‖⁻¹≤ε:=by rw [←inv_inv ε];exact (inv_le_inv₀ xp (inv_pos.mpr ε0)).mpr (re.trans X.le)
    refine ⟨⟨(inv_pos.mpr xp).le,q⟩,?_⟩
    change dist (‖x‖⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),inv_mul_cancel₀ xp.ne']
  have ud:ContDiffAt ℝ ∞ originalActualRadiusDirection x:=by
    have nx:x≠0:=norm_pos_iff.mp xp
    exact ((contDiffAt_norm ℝ nx).inv xp.ne').prodMk
      (actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt (isOpen_compl_singleton.mem_nhds nx))
  have cg (i j:Ix4):ContDiffAt ℝ ∞ (fun y=>knActualCompactPhysicalMatrix P (originalActualRadiusDirection y) i j) x:=
    ((kn_actual_compact_matrix_all_coefficients_smooth P i j).contDiffAt (O.mem_nhds fit)).comp x ud
  refine ⟨(room (b x) nr).1,?_⟩
  intro i j
  have db:DifferentiableAt ℝ (fun z=>b z i j) x:=(((cg 0 i.succ).mul (cg 0 j.succ)).sub ((cg 0 0).mul (cg i.succ j.succ))).differentiableAt (by simp)
  refine ⟨(room (b x) nr).2 i j,(val i j).trans (ηc.trans (min_le_right _ _)),val i j,db,?_⟩
  intro k
  have z:=price 1 i j x r
  rw [norm_iteratedFDeriv_one] at z
  change ‖fderiv ℝ (fun z=>b z i j-if i=j then 1 else 0) x‖≤_ at z
  rw [(db.hasFDerivAt.sub_const _).fderiv] at z
  have v:‖fderiv ℝ (fun z=>b z i j) x (endUnitAxis k)‖≤‖fderiv ℝ (fun z=>b z i j) x‖:=by
    simpa only [actual_recovery_end_axis_norm,mul_one] using (fderiv ℝ (fun z=>b z i j) x).le_opNorm (endUnitAxis k)
  change |fderiv ℝ (fun z=>b z i j) x (endUnitAxis k)|≤_
  rw [←Real.norm_eq_abs]
  exact v.trans (z.trans (div_le_div_of_nonneg_right (by linarith only [ct i j,(c0 0 i j).le]) (pow_nonneg xp.le 3)))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_full_written_optical_metric_is_symmetric
#print axioms EMClassification.KNConverse.kn_actual_far_optical_target_has_uniform_invertibility_and_first_two_physical_prices
