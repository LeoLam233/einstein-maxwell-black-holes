import integration_tod3.SpinActualTheOriginalUnreflectedPhysicalBulkPaysTheNormalizedDiracDerivativeInEveryTrueNativeChart
import integration_tod3.SpinActualOneSidedRaysExactElectric
import integration_tod3.SpinActualOuterUniformMetricVolume
import integration_tod3.RecoveryActualOuterChordEstimate
import integration_tod3.PairedFluxActualMovingAngularErnst

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7700000

theorem actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres
    {X:Type*} {f:Filter X} (ell:SpaceModel→ℝ) (L:ℝ)
    (sph:∀x:ℝ→SpaceModel,(∀ᶠr in atTop,‖x r‖=r)→Tendsto (fun r=>ell (x r)/r) atTop (𝓝 L))
    (y:X→SpaceModel) (far:Tendsto (fun x=>‖y x‖) f atTop):
    Tendsto (fun x=>ell (y x)/‖y x‖) f (𝓝 L):=by
  apply Metric.tendsto_nhds.mpr
  intro ε εp
  obtain ⟨s,hs⟩:=actual_outer_uniform_exterior_from_all_true_moving_spheres
    (fun z=>dist (ell z/‖z‖) L<ε) (fun p rad=>by
      filter_upwards [rad,(Metric.tendsto_nhds.mp (sph p rad) ε εp)] with r hr h
      simpa only [hr] using h) (endUnitAxis 0) (Recovery.actual_recovery_end_axis_norm 0)
  exact (far.eventually_ge_atTop s).mono (fun x hx=>hs _ hx)

variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_on_the_one_true_original_end_the_radial_metric_and_physical_electric_estimates_generate_all_genuine_anchoring_rays_and_their_exact_marked_depth
    (D:ActualSpinEndHeightCover M I) (p:M) (i:I) (Λ:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (sy:∀y∈(A.chart p).target,∀j k,A.metric p y j k=A.metric p y k j)
    (po:∀y∈(A.chart p).target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (R K:ℝ) (K₀:0≤K) (ell:SpaceModel→ℝ)
    (outer:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖ ∧ Λ ((A.chart p).symm y)=ell y)
    (price:∀y:SpaceModel,R≤‖y‖→|actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y/2-1|≤K*((1+Real.log ‖y‖)/‖y‖))
    (sc:∀x:ℝ→SpaceModel,(∀ᶠr in atTop,‖x r‖=r)→Tendsto (fun r=>r^2 • A.metric p (x r)) atTop (𝓝 1))
    (lc:∀x:ℝ→SpaceModel,(∀ᶠr in atTop,‖x r‖=r)→Tendsto (fun r=>ell (x r)/r) atTop (𝓝 1)):
    ∃C:ActualMarkedOneSidedRays (A:=A) D univ (actualPhysicalTransportNativeEPlus E Z) GraphUnitSphere actualSpinAngularMeasure,
      C.map=actualMarkedPolarRayMap A p ∧ R≤Real.exp C.s₀ ∧
      (∀y:SpaceModel,Real.exp C.s₀≤‖y‖→y∈(A.chart p).target ∧ D.height ((A.chart p).symm y)=Real.log ‖y‖ ∧
        (∀j k,|(‖y‖^2 • A.metric p y) j k|≤2)) ∧
      (∀a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t) ∧
      (∀a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1)) ∧
      (∀a t,C.s₀≤t→let y:=actualSpinPolarLog (a,t);actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y=2*C.electric a t) ∧
      (∀a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀)) ∧
      (∀a,(∫t in Ici C.s₀,|C.electric a t-1|)≤4*K*Real.exp (-C.s₀/2)):=by
  obtain ⟨R₁,metric⟩:=actual_outer_same_scaled_metric_produces_late_uniform_control (A.metric p) ell sc lc (endUnitAxis 0) (Recovery.actual_recovery_end_axis_norm 0)
  obtain ⟨s,sp,sr,sk⟩:=actual_outer_choose_one_log_radius_for_both_fixed_prices (max R (max R₁ (Real.exp 2))) K K₀
  have sr₀:R≤Real.exp s:=(le_max_left _ _).trans sr.le
  have sr₁:R₁≤Real.exp s:=(le_max_left _ _).trans ((le_max_right _ _).trans sr.le)
  have s₂:2≤s:=Real.exp_le_exp.mp ((le_max_right _ _).trans ((le_max_right _ _).trans sr.le))
  have P (a:GraphUnitSphere) (t:ℝ) (ht:s≤t):actualMarkedPolarRayMap A p (a,t)=(A.chart p).symm (actualSpinPolarLog (a,t)):=by
    classical
    let z:=actualSpinPolarLog (a,t)
    have m: R≤‖z‖:=by rw [show ‖z‖=Real.exp t from actual_spinPolarLog_radius _];exact sr₀.trans (Real.exp_le_exp.mpr ht)
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (outer z m).1
  have data (y:SpaceModel) (hy:Real.exp s≤‖y‖):y∈(A.chart p).target ∧ D.height ((A.chart p).symm y)=Real.log ‖y‖ ∧ ∀j k,|(‖y‖^2 • A.metric p y) j k|≤2:=by
    have O:=outer y (sr₀.trans hy)
    have l:s≤Real.log ‖y‖:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hy
    refine ⟨O.1,?_,(metric y (sr₁.trans hy)).2.2.1⟩
    rw [D.height_on_end i O.2.1,O.2.2.1,actual_spin_depth_profile_far _ (s₂.trans l)]
  have depths (a:GraphUnitSphere) (t:ℝ) (ht:s≤t):actualMarkedPolarRayMap A p (a,t)∈D.tail i ∧ D.depth i (actualMarkedPolarRayMap A p (a,t))=t ∧ D.height (actualMarkedPolarRayMap A p (a,t))=t ∧ Λ (actualMarkedPolarRayMap A p (a,t))=ell (actualSpinPolarLog (a,t)):=by
    rw [P a t ht]
    have high: Real.exp s≤‖actualSpinPolarLog (a,t)‖:=by rw [actual_spinPolarLog_radius];exact Real.exp_le_exp.mpr ht
    have O:=outer _ (sr₀.trans high)
    refine ⟨O.2.1,?_,?_,O.2.2.2⟩
    · rw [O.2.2.1,actual_spinPolarLog_radius,Real.log_exp]
    · rw [(data _ high).2.1,actual_spinPolarLog_radius,Real.log_exp]
  have ec (j:Ix3):ContinuousOn (fun y=>actualPhysicalTransportNativeEPlus E Z p y j) (A.halfWrittenTarget univ p):=
    (actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart E Z p sy po j).continuousOn.mono (fun _ h=>h.1)
  obtain ⟨C,Cs,Cm,Ce,Ci⟩:=actual_true_open_half_registered_rays_with_exact_native_electric_read D univ (actualPhysicalTransportNativeEPlus E Z) p s ec
    (fun y hy=>⟨(data y hy).1,Set.mem_univ _⟩) (fun y hy=>(metric y (sr₁.trans hy)).2.1) (fun a t h=>(depths a t h).2.2.1) sy po K K₀ sp sk (fun y h=>price y (sr₀.trans h))
  refine ⟨C,Cm,Cs ▸ sr₀,Cs ▸ data,?_,?_,(fun a t h=>Ce a t (Cs ▸ h)),(fun a=>(Ci a).1),fun a=>(Ci a).2.trans_eq (congrArg (fun u:ℝ=>4*K*Real.exp (-u/2)) Cs.symm)⟩
  · intro a
    rw [Cm]
    exact (eventually_ge_atTop s).mono (fun t ht=>⟨(depths a t ht).1,(depths a t ht).2.1⟩)
  · intro a
    rw [Cm]
    have rad:Tendsto (fun t=>‖actualSpinPolarLog (a,t)‖) atTop atTop:=by simpa only [actual_spinPolarLog_radius] using Real.tendsto_exp_atTop
    have v:=actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres ell 1 lc (fun t=>actualSpinPolarLog (a,t)) rad
    apply v.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [(depths a t ht).2.2.2,actual_spinPolarLog_radius,Real.exp_neg,div_eq_mul_inv]

#print axioms actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres
#print axioms actual_spin_on_the_one_true_original_end_the_radial_metric_and_physical_electric_estimates_generate_all_genuine_anchoring_rays_and_their_exact_marked_depth
end
end EMClassification.Tod3.SpinEnd