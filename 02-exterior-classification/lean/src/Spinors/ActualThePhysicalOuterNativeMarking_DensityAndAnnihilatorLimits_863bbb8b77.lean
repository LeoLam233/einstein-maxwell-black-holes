import integration_tod3.SpinActualOneGenuineGrowingTraceAndTheOriginalPhysicalRadialMaxwellRemainderCloseAllItsTrueEndRims
import integration_tod3.SpinActualTheSingleOriginalPolarEndSuppliesAllTrueRaysTheirCommonGreenGrowthAndTheExactRadialElectricAnnulus
import integration_tod3.RestNewtonActualHarmonicFarRays

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry RestNewton
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6900000

theorem actual_spin_the_sharp_log_remainder_on_the_original_selected_cartesian_end_tends_to_zero :
    Tendsto (fun r:ℝ=>(1+Real.log r)/r) atTop (𝓝 0):=by
  have t:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (1+Real.log 2)
  have v:=actual_rest_log_half_over_radius_zero.add t
  rw [mul_zero,add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [Real.log_div hr.ne' (by norm_num : (2:ℝ)≠0)]
  ring

theorem actual_spin_the_scaled_original_metric_and_one_pointwise_radial_Maxwell_estimate_give_the_two_actual_physical_annihilator_limits
    (h:SpatialCov2) (e:SpaceModel→ℝ) (R K:ℝ)
    (metric:∀x:ℝ→SpaceModel,(∀ᶠr in atTop,‖x r‖=r)→Tendsto (fun r=>r^2 • h (x r)) atTop (𝓝 1))
    (maxwell:∀y:SpaceModel,R≤‖y‖→|e y/2-1|≤K*((1+Real.log ‖y‖)/‖y‖)):
    ∀x:ℝ→SpaceModel,(∀ᶠr in atTop,‖x r‖=r)→
      Tendsto (fun r=>r^3*actualHorizontalChartDensity h (x r)) atTop (𝓝 1) ∧ Tendsto (fun r=>e (x r)) atTop (𝓝 2):=by
  intro x rad
  constructor
  · have d:Continuous (fun a:SpinRealMatrix=>a.det):=continuous_id.matrix_det
    have t:=Real.continuous_sqrt.continuousAt.tendsto.comp (d.continuousAt.tendsto.comp (metric x rad))
    change Tendsto (fun r=>Real.sqrt ((r^2 • h (x r)).det)) atTop (𝓝 (Real.sqrt ((1:SpinRealMatrix).det))) at t
    rw [Matrix.det_one,Real.sqrt_one] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have eq:(r^2 • h (x r)).det=(r^3)^2*(h (x r)).det:=by rw [Matrix.det_smul,Fintype.card_fin];ring
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r^3)]
    rfl
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have limit:=actual_spin_the_sharp_log_remainder_on_the_original_selected_cartesian_end_tends_to_zero.const_mul (2*K)
    rw [mul_zero] at limit
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit (Eventually.of_forall (fun _=>norm_nonneg _))
    filter_upwards [rad,eventually_ge_atTop R] with r eq hr
    have P:=maxwell (x r) (by rw [eq];exact hr)
    rw [eq] at P
    rw [Real.norm_eq_abs,show e (x r)-2=2*(e (x r)/2-1) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    linarith only [P]

variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_native_unbounded_original_radius_forces_the_physical_lapse_to_grow_on_the_whole_selected_end_filter
    (D:ActualSpinEndHeightCover M I) (i:I) (p:M) (Λ:M→ℝ) (T:D.tail i⊆(A.chart p).source)
    (rad:∀ᶠx in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x))
    (C:ℝ) (sph:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>Λ ((A.chart p).symm (z r))/r) atTop (𝓝 1)):
    Tendsto (fun x=>‖A.chart p x‖) (D.markedEndFilter i) atTop ∧
      (∀ᶠx in D.markedEndFilter i,C^2+1<‖A.chart p x‖^2) ∧ Tendsto Λ (D.markedEndFilter i) atTop:=by
  have far:Tendsto (fun x=>‖A.chart p x‖) (D.markedEndFilter i) atTop:=
    (Real.tendsto_exp_atTop.comp (actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i)).congr' (rad.mono (fun _ h=>h.symm))
  have dep:∀ᶠx in D.markedEndFilter i,C^2+1<‖A.chart p x‖^2:=by
    filter_upwards [far.eventually_ge_atTop (C^2+2)] with x high
    nlinarith only [sq_nonneg C,high,sq_nonneg (‖A.chart p x‖-1)]
  have l:=actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres (Λ ∘ (A.chart p).symm) 1 sph (A.chart p) far
  have et:∀ᶠx in D.markedEndFilter i,x∈D.tail i:=(D.eventually_on_same_marked_end i _).2 ⟨0,fun _ hx _=>hx⟩
  refine ⟨far,dep,tendsto_atTop.mpr (fun s=>?_)⟩
  filter_upwards [et,l.eventually_const_le (by norm_num : (1:ℝ)/2<1),far.eventually_ge_atTop (2*|s|+2)] with x inE h k
  simp only [Function.comp_apply,(A.chart p).left_inv (T inE)] at h
  have np:0<‖A.chart p x‖:=by linarith only [k,abs_nonneg s]
  have est:=(le_div_iff₀ np).mp h
  linarith only [est,k,le_abs_self s]

#print axioms actual_spin_the_scaled_original_metric_and_one_pointwise_radial_Maxwell_estimate_give_the_two_actual_physical_annihilator_limits
#print axioms actual_spin_the_native_unbounded_original_radius_forces_the_physical_lapse_to_grow_on_the_whole_selected_end_filter
end
end EMClassification.Tod3.SpinEnd