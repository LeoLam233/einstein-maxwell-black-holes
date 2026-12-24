import integration_tod3.SpinActualDistinguishedCylinderLogHeightHasPhysicalGradientControl
import TOD2_C30R_ACTUAL_THE_ACTUAL_UNSCALED_HARMONIC_METRIC_AND_LOG_COVECTOR_TAILS_FORCE_THE_INTRINSIC_NON_MP_ROUND_SCALE_TO_BE_THE_SAME_ORIGINAL_ADM_MASS_IN_ANY_MOVING_SOURCE_CHART_M327

/-! At infinity the exact eikonal law can be tested on true interior
contacts of blow-ups, rather than on an arbitrarily fixed radial ray.
Only uniform values of the potential minus log radius and of the true
Gram are used. No second derivatives, rate of convergence or extra
first-order asymptotic expansion enter this calibration. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SwitchedFlux SpinEnd SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

private theorem kn_actual_cofinal_read_of_every_moving_spherical_value
    {V:Type*} [TopologicalSpace V] (f:SpaceModel→V) (a:V)
    (read:∀x:ℝ→SpaceModel,(∀ᶠr:ℝ in atTop,‖x r‖=r)→Tendsto (fun r=>f (x r)) atTop (𝓝 a))
    (x:ℝ→SpaceModel) (esc:Tendsto (fun r=>‖x r‖) atTop atTop):
    Tendsto (fun r=>f (x r)) atTop (𝓝 a):=by
  refine tendsto_def.mpr ?_
  intro U hu
  obtain ⟨R,allY⟩:=actual_outer_uniform_exterior_from_all_true_moving_spheres
    (fun y=>f y ∈ U) (fun y hy=>(read y hy).eventually_mem hu)
    (endUnitAxis 0) (actual_recovery_end_axis_norm 0)
  exact (esc.eventually_ge_atTop R).mono (fun r h=>allY _ h)

theorem kn_actual_the_exact_original_unscaled_logarithmic_end_values_and_moving_Gram_produce_actual_cofinal_contacts_with_the_full_first_jet_of_the_electric_log_potential_and_the_same_metric_at_those_identical_points
    (u:SpaceModel→ℝ) (h:SpaceModel→SpinRealMatrix) (c:ℝ) (lim:SpinRealMatrix)
    (smooth:∃R:ℝ,∀y:SpaceModel,R<‖y‖→DifferentiableAt ℝ u y)
    (vals:∀x:ℝ→SpaceModel,(∀ᶠr:ℝ in atTop,‖x r‖=r)→
       Tendsto (fun r:ℝ=>u (x r)-Real.log r) atTop (𝓝 c))
    (metric:∀x:ℝ→SpaceModel,(∀ᶠr:ℝ in atTop,‖x r‖=r)→
       Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 lim)):
    ∃x:ℝ→SpaceModel,Tendsto (fun r=>‖x r‖) atTop atTop ∧
      Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 lim) ∧
      ∀i:Ix3,Tendsto (fun r:ℝ=>r*fderiv ℝ u (x r) (endUnitAxis i))
        atTop (𝓝 ((endUnitAxis 0) i)):=by
  classical
  obtain ⟨R,smooth⟩:=smooth
  let e:=endUnitAxis 0
  let K:=Metric.closedBall e (1/2:ℝ)
  have en:‖e‖=1:=actual_recovery_end_axis_norm 0
  have ek:e∈K:=Metric.mem_closedBall_self (by norm_num)
  have lower(y:SpaceModel)(hy:y∈K):(1/2:ℝ)≤‖y‖:=by
    have d:=Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at d
    have l:=norm_sub_norm_le e y
    rw [en,norm_sub_rev e y] at l
    linarith only [d,l]
  let base:=fun (r:ℝ)(y:SpaceModel)=>u (r • y)-Real.log r-Real.log ‖y‖
  let score:=fun (r:ℝ)(y:SpaceModel)=>base r y-‖y-e‖^2
  have diffLog(y:SpaceModel)(hy:y∈K):DifferentiableAt ℝ (fun z:SpaceModel=>Real.log ‖z‖) y:=by
    have yp:0<‖y‖:=(by norm_num: 0<(1/2:ℝ)).trans_le (lower y hy)
    have smoothNorm : ContDiffAt ℝ 1 (fun z : SpaceModel => ‖z‖) y :=
      contDiffAt_norm ℝ (norm_pos_iff.mp yp)
    have logNorm : ContDiffAt ℝ 1 (fun z : SpaceModel => Real.log ‖z‖) y := smoothNorm.log yp.ne'
    exact logNorm.differentiableAt (by norm_num)
  have choice(r:ℝ):∃w∈K,(∀z∈K,DifferentiableAt ℝ u (r • z))→∀y∈K,score r y≤score r w:=by
    by_cases d:∀z∈K,DifferentiableAt ℝ u (r • z)
    · have cc:ContinuousOn (score r) K:=by
        intro z hz
        let A:SpaceModel→L[ℝ]SpaceModel:=r • ContinuousLinearMap.id ℝ SpaceModel
        have ca : ContinuousAt (fun v : SpaceModel => r • v) z := A.continuous.continuousAt
        have us:ContinuousAt (fun v:SpaceModel=>u (r • v)) z := (d z hz).continuousAt.comp ca
        exact (((us.sub continuousAt_const).sub (diffLog z hz).continuousAt).sub
          ((continuousAt_id.sub continuousAt_const).norm.pow 2)).continuousWithinAt
      obtain ⟨w,mem,top⟩:=(isCompact_closedBall e (1/2:ℝ)).exists_isMaxOn (f:=score r) ⟨e,ek⟩ cc
      exact ⟨w,mem,fun _ y hy=>top hy⟩
    · exact ⟨e,ek,fun a=>(d a).elim⟩
  choose w wk cap using choice
  have escaped(v:ℝ→SpaceModel)(vk:∀r,v r∈K):Tendsto (fun r:ℝ=>‖r • v r‖) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max (2*b) 0)] with r hr
    have rp:0≤r:=(le_max_right ..).trans hr
    rw [norm_smul,Real.norm_of_nonneg rp]
    have l:=mul_le_mul_of_nonneg_left (lower _ (vk r)) rp
    linarith only [l,(le_max_left (2*b) 0).trans hr]
  have trueVal(v:ℝ→SpaceModel)(vk:∀r,v r∈K):Tendsto (fun r=>base r (v r)) atTop (𝓝 c):=by
    have allr(x:ℝ→SpaceModel)(rad:∀ᶠr:ℝ in atTop,‖x r‖=r):
        Tendsto (fun r:ℝ=>u (x r)-Real.log ‖x r‖) atTop (𝓝 c):=
      (vals x rad).congr' (rad.mono (fun r hr=>by
        change u (x r) - Real.log r = u (x r) - Real.log ‖x r‖
        rw [hr]))
    have a:=kn_actual_cofinal_read_of_every_moving_spherical_value (fun y=>u y-Real.log ‖y‖)
      c allr (fun r=>r • v r) (escaped v vk)
    apply a.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    change u (r • v r)-Real.log ‖r • v r‖=u (r • v r)-Real.log r-Real.log ‖v r‖
    have vp:0<‖v r‖:=(by norm_num:0<(1/2:ℝ)).trans_le (lower _ (vk r))
    rw [norm_smul,Real.norm_of_nonneg rp.le,Real.log_mul rp.ne' vp.ne']
    ring
  have late:∀ᶠr:ℝ in atTop,∀z∈K,DifferentiableAt ℝ u (r • z):=by
    filter_upwards [eventually_gt_atTop (max (2*R) 0)] with r hr
    intro z hz
    apply smooth
    have rp:0<r:=(le_max_right ..).trans_lt hr
    rw [norm_smul,Real.norm_of_nonneg rp.le]
    have l:=mul_le_mul_of_nonneg_left (lower z hz) rp.le
    linarith only [l,(le_max_left (2*R) 0).trans_lt hr]
  have bw:=(trueVal w wk).sub (trueVal (fun _=>e) (fun _=>ek))
  rw [sub_self] at bw
  have close:Tendsto (fun r:ℝ=>‖w r-e‖^2) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun r=>sq_nonneg _)) ?_ bw
    filter_upwards [late] with r h
    have o:=cap r h e ek
    change base r e-‖e-e‖^2≤base r (w r)-‖w r-e‖^2 at o
    simp only [sub_self,norm_zero,zero_pow (by decide:2≠0),sub_zero] at o
    linarith only [o]
  have wt:Tendsto w atTop (𝓝 e):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using close.sqrt
  have inside:∀ᶠr in atTop,w r∈Metric.ball e (1/2:ℝ):=
    wt.eventually (Metric.ball_mem_nhds _ (by norm_num))
  refine ⟨fun r=>r • w r,escaped w wk,?_,?_⟩
  · have metricOnShell (x : ℝ → SpaceModel) (rad : ∀ᶠ r : ℝ in atTop, ‖x r‖ = r) :
        Tendsto (fun r : ℝ => ‖x r‖^2 • h (x r)) atTop (𝓝 lim) := by
      apply (metric x rad).congr'
      filter_upwards [rad] with r hr
      change r^2 • h (x r) = ‖x r‖^2 • h (x r)
      rw [hr]
    have normalized : Tendsto (fun r : ℝ => ‖r • w r‖^2 • h (r • w r)) atTop (𝓝 lim) :=
      kn_actual_cofinal_read_of_every_moving_spherical_value (fun z : SpaceModel => ‖z‖^2 • h z)
        lim metricOnShell (fun r : ℝ => r • w r) (escaped w wk)
    have n:=wt.norm.pow 2
    rw [en,one_pow] at n
    have b:=n.inv₀ one_ne_zero
    rw [inv_one] at b
    have both:=b.smul normalized
    rw [one_smul] at both
    apply both.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have wp:0<‖w r‖:=(by norm_num:0<(1/2:ℝ)).trans_le (lower _ (wk r))
    change (‖w r‖^2)⁻¹ • (‖r • w r‖^2 • h (r • w r)) = r^2 • h (r • w r)
    rw [smul_smul,norm_smul,Real.norm_of_nonneg rp.le,mul_pow]
    apply congrArg (fun k:ℝ=>k • h (r • w r))
    field_simp [wp.ne']
  · intro i
    have ev:Tendsto (fun r=>(w r) i) atTop (𝓝 (e i)):=((EuclideanSpace.proj i).continuous.tendsto e).comp wt
    have n:=wt.norm.pow 2
    rw [en,one_pow] at n
    have b:=n.inv₀ one_ne_zero
    rw [inv_one] at b
    have j:=(b.mul ev).add ((ev.sub_const (e i)).const_mul 2)
    rw [one_mul,sub_self,mul_zero,add_zero] at j
    apply j.congr'
    filter_upwards [late,inside] with r d iw
    let z:=w r
    have zk:z∈K:=wk r
    have maxPt:IsLocalMax (score r) z:=by
      change ∀ᶠ y in 𝓝 z,score r y≤score r z
      exact (Metric.isOpen_ball.eventually_mem iw).mono (fun y hy=>cap r d y (Metric.ball_subset_closedBall hy))
    let A:SpaceModel→L[ℝ]SpaceModel:=r • ContinuousLinearMap.id ℝ SpaceModel
    have J:=((((d z zk).hasFDerivAt.comp z A.hasFDerivAt).sub_const (Real.log r)).sub
      (diffLog z zk).hasFDerivAt).sub (((hasFDerivAt_id (𝕜:=ℝ) z).sub_const e).norm_sq)
    change HasFDerivAt (score r) _ z at J
    have v:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (J.fderiv.symm.trans maxPt.fderiv_eq_zero)
    change (fderiv ℝ u (r • z)) (r • endUnitAxis i)-
      (fderiv ℝ (fun y:SpaceModel=>Real.log ‖y‖) z) (endUnitAxis i)-
      (2:ℕ) • inner ℝ (z-e) (endUnitAxis i)=0 at v
    have zp:0<‖z‖:=(by norm_num:0<(1/2:ℝ)).trans_le (lower z zk)
    have rad:=actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative z (norm_pos_iff.mp zp) i
    change (fderiv ℝ (fun y:SpaceModel=>Real.log ‖y‖) z) (endUnitAxis i)=_ at rad
    have ax:inner ℝ (z-e) (endUnitAxis i)=z i-e i:=by
      rw [real_inner_comm,endUnitAxis_basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      simp
    rw [map_smul,smul_eq_mul,rad,two_nsmul,ax] at v
    change (‖z‖^2)⁻¹*z i+2*(z i-e i)=r*(fderiv ℝ u (r • z)) (endUnitAxis i)
    linarith only [v]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_exact_original_unscaled_logarithmic_end_values_and_moving_Gram_produce_actual_cofinal_contacts_with_the_full_first_jet_of_the_electric_log_potential_and_the_same_metric_at_those_identical_points
