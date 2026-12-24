import integration_tod3.SpinActualTheOriginalPhysicalCartesianInverseIsCofinalOnTheMarkedEndAndReturnsTheUnscaledMetricFromItsOwnConformalSlotLimit
import integration_tod3.SpinActualOuterUniformMetricVolume

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_true_raw_conformal_metric_and_reciprocal_old_ADM_lapse_give_the_unscaled_squared_mass_in_every_direction
    (D:ActualSpinEndHeightCover M I) (p:M) (i:I) (R μ:ℝ) (mp:0<μ) (Λ:M→ℝ)
    (cof:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (lc:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>Λ ((A.chart p).symm (z r))/r) atTop (𝓝 μ⁻¹))
    (near:Tendsto (fun x j k=>nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x) j k) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (z:ℝ→SpaceModel) (rr:∀ᶠr in atTop,‖z r‖=r):
    Tendsto (fun r=>r^2 • A.metric p (z r)) atTop (𝓝 (μ^2 • (1:SpinRealMatrix))):=by
  let ell:=Λ ∘ (A.chart p).symm
  have tr:=actual_spin_the_original_ADM_inverse_sends_every_original_moving_sphere_to_the_true_marked_end_filter D p i R cof z rr
  have valid:∀ᶠr in atTop,z r∈(A.chart p).target:=by
    filter_upwards [rr,eventually_ge_atTop R] with r eq hi
    exact (cof _ (eq.symm ▸ hi)).1
  have lim:Tendsto (fun r=>r/ell (z r)) atTop (𝓝 μ):=by
    simpa only [ell,Function.comp_apply,inv_div,inv_inv] using (lc z rr).inv₀ (inv_ne_zero mp.ne')
  have nz:∀ᶠr in atTop,ell (z r)≠0:=by
    filter_upwards [(lc z rr).eventually_ne (inv_ne_zero mp.ne')] with r h
    exact fun E=>h (by change ell (z r)/r=0;rw [E,zero_div])
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  have u:=((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp near) j)) k).comp tr
  have uf:Tendsto (fun r=>ell (z r)^2 * A.metric p (z r) j k) atTop (𝓝 ((1:SpinRealMatrix) j k)):=by
    apply u.congr';filter_upwards [valid] with r h
    change nativeSpinConformalMetric (A.metric p) ell (A.chart p ((A.chart p).symm (z r))) j k=_
    rw [(A.chart p).right_inv h];rfl
  have v:=(lim.pow 2).mul uf
  have done₁:Tendsto (fun r=>(r/ell (z r))^2*(ell (z r)^2*A.metric p (z r) j k)) atTop (𝓝 ((μ^2 • (1:SpinRealMatrix)) j k)):=by simpa only [Matrix.smul_apply,smul_eq_mul] using v
  apply done₁.congr'
  filter_upwards [nz] with r e
  change _=r^2*A.metric p (z r) j k
  field_simp

theorem actual_spin_the_old_H_cartesian_metric_keeps_its_cube_of_mass_volume_density_and_its_finite_true_radial_speed_bound
    (h:SpatialCov2) (μ:ℝ) (mp:0<μ)
    (sc:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>r^2 • h (z r)) atTop (𝓝 (μ^2 • (1:SpinRealMatrix)))):
    (∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>r^3*actualHorizontalChartDensity h (z r)) atTop (𝓝 (μ^3))) ∧
    ∃R:ℝ,∀y:SpaceModel,R≤‖y‖→ 1≤(2/μ^3)*(‖y‖^3*actualHorizontalChartDensity h y) ∧
      (∀i j,|(‖y‖^2 • h y) i j|≤μ^2+1):=by
  have density (z:ℝ→SpaceModel) (rr:∀ᶠr in atTop,‖z r‖=r):
      Tendsto (fun r=>r^3*actualHorizontalChartDensity h (z r)) atTop (𝓝 (μ^3)):=by
    have C:Continuous (fun H:SpinRealMatrix=>H.det):=continuous_id.matrix_det
    have lim:=Real.continuous_sqrt.continuousAt.tendsto.comp (C.continuousAt.tendsto.comp (sc z rr))
    have M:Real.sqrt ((μ^2 • (1:SpinRealMatrix)).det)=μ^3:=by
      have eq:(μ^2 • (1:SpinRealMatrix)).det=(μ^3)^2:=by rw [Matrix.det_smul,Matrix.det_one,Fintype.card_fin];ring
      rw [eq,Real.sqrt_sq (by positivity)]
    rw [M] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    change Real.sqrt ((r^2 • h (z r)).det)=_
    have eq:(r^2 • h (z r)).det=(r^3)^2*(h (z r)).det:=by rw [Matrix.det_smul,Fintype.card_fin];ring
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r^3)]
    rfl
  refine ⟨density,actual_outer_uniform_exterior_from_all_true_moving_spheres _ ?_ (endUnitAxis 0) (Recovery.actual_recovery_end_axis_norm 0)⟩
  intro z rr
  have D:∀ᶠr:ℝ in atTop,μ^3/2≤r^3*actualHorizontalChartDensity h (z r):=(density z rr).eventually_const_le (half_lt_self (pow_pos mp 3))
  have S:∀ᶠr:ℝ in atTop,∀i j,|(r^2 • h (z r)) i j|≤μ^2+1:=by
    rw [Filter.eventually_all];intro i;rw [Filter.eventually_all];intro j
    have P:=(tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (sc z rr) i) j).abs
    apply P.eventually_le_const
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · rw [mul_one,abs_of_nonneg (sq_nonneg μ)]
      linarith
    · rw [mul_zero,abs_zero]
      positivity
  filter_upwards [rr,D,S] with r eq d h₁
  rw [eq]
  refine ⟨?_,h₁⟩
  calc (1:ℝ)=(2/μ^3)*(μ^3/2):=by field_simp [mp.ne']
       _≤_:=mul_le_mul_of_nonneg_left d (by positivity)
#print axioms actual_spin_the_true_raw_conformal_metric_and_reciprocal_old_ADM_lapse_give_the_unscaled_squared_mass_in_every_direction
#print axioms actual_spin_the_old_H_cartesian_metric_keeps_its_cube_of_mass_volume_density_and_its_finite_true_radial_speed_bound
end
end EMClassification.Tod3.SpinEnd
