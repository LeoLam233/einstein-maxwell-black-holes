import integration_tod3.RecoveryActualMPRegularMeanValue

/-! The observation point and outer ball use the same center.
The outer flux need only be a finite constant, not already the
physical total charge; decay alone removes the weighted outer term. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_sphere_traces_of_local_field
    (V : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (Vc : ContDiffOn ℝ 1 V O) (b : SpaceModel) (r : ℝ)
    (inside : ∀ ang : GraphUnitSphere,actualMPGreenSpherePoint b r ang∈O) :
    Continuous (fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint b r ang)) ∧
    Continuous (fun ang : GraphUnitSphere=>fderiv ℝ V (actualMPGreenSpherePoint b r ang) ang.val) := by
  let f := fun ang : GraphUnitSphere=>actualMPGreenSpherePoint b r ang
  have fc : Continuous f :=
    (show Continuous (fun _ : GraphUnitSphere=>b) from continuous_const).add
      ((show Continuous (fun _ : GraphUnitSphere=>r) from continuous_const).smul continuous_subtype_val)
  have d : ContDiffOn ℝ 0 (fderiv ℝ V) O := Vc.fderiv_of_isOpen Oo (by norm_num)
  have g : Continuous (fderiv ℝ V ∘ f) :=
    continuousOn_univ.mp (d.continuousOn.comp fc.continuousOn (fun ang _=>inside ang))
  exact ⟨continuousOn_univ.mp (Vc.continuousOn.comp fc.continuousOn (fun ang _=>inside ang)),
    g.clm_apply continuous_subtype_val⟩

theorem actual_MP_any_continuous_true_sphere_trace_integrable
    (f : GraphUnitSphere→ℝ) (fc : Continuous f) :
    Integrable f (volume : Measure SpaceModel).toSphere := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  exact fc.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

theorem actual_MP_green_same_center_current
    (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) (rp : 0<r) :
    actual_MP_spherical_flux (actualMPWrittenGreenCurrent (actualMPGreenKernel a) V) a r =
      ∫ ang : GraphUnitSphere,actualMPGreenSphereDensity V a r ang ∂(volume : Measure SpaceModel).toSphere := by
  unfold actual_MP_spherical_flux
  apply integral_congr_ae
  exact Eventually.of_forall (fun ang=>actual_MP_current_radial_face_is_original_density V a r ang rp)

theorem actual_MP_center_green_trace_tends_to_value
    (V : SpaceModel→ℝ) (a : SpaceModel) (VC : ContDiffAt ℝ 2 V a) :
    Tendsto (fun r=>actual_MP_spherical_flux (actualMPWrittenGreenCurrent (actualMPGreenKernel a) V) a r)
      (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi*V a)) := by
  have h : ∀ᶠ x : SpaceModel in 𝓝 a,ContDiffAt ℝ 2 V x := VC.eventually (by simp)
  obtain ⟨d,d0,ball⟩ := Metric.mem_nhds_iff.mp h
  have seq : ∀ᶠ r in 𝓝[>] (0:ℝ),0 < r ∧ r < d := by
    have N : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ) := self_mem_nhdsWithin
    have M : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Iio d :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d0)
    exact N.and M
  have i : ∀ᶠ r in 𝓝[>] (0:ℝ),Integrable (actualMPGreenSphereDensity V a r)
      (volume : Measure SpaceModel).toSphere := seq.mono (fun r hp=>by
    have inside (ang : GraphUnitSphere) : actualMPGreenSpherePoint a r ang∈Metric.ball a d := by
      rw [Metric.mem_ball,actual_MP_sphere_ray_dist,abs_of_pos hp.1]
      exact hp.2
    have c : ContDiffOn ℝ 1 V (Metric.ball a d) := fun x hx=>
      ((show ContDiffAt ℝ 2 V x from ball hx).of_le (by norm_num)).contDiffWithinAt
    obtain ⟨F,G⟩ := actual_MP_sphere_traces_of_local_field V _ isOpen_ball c a r inside
    exact (actual_MP_any_continuous_true_sphere_trace_integrable _ G).const_mul _ |>.add
      (actual_MP_any_continuous_true_sphere_trace_integrable _ F))
  have fd : ContinuousAt (fderiv ℝ V) a :=
    (VC.fderiv_right (m:=0) (by norm_num)).continuousAt
  have P := (actual_MP_Green_inner_center_flux_limit V a VC.continuousAt fd i).neg
  have sign : -(-4*Real.pi*V a)=4*Real.pi*V a := by ring
  rw [sign] at P
  apply P.congr'
  exact seq.mono (fun r hp=> by simpa only [neg_neg] using (actual_MP_green_same_center_current V a r hp.1).symm)

theorem actual_MP_outer_nominal_flux_constant_from_inner_faces
    {I : Type*} [Fintype I] (p : I→SpaceModel) (b : SpaceModel) (R δ : ℝ) (R0 : 0<R)
    (wide : ∀ i,dist (p i) b+2*δ < R)
    (apart : ∀ i j,i≠j→8*δ≤dist (p i) (p j))
    (r : I→ℝ) (r0 : ∀ i,0 < r i) (rδ : ∀ i,r i≤δ)
    (V : SpaceModel→ℝ) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0) :
    actualMPOuterRadialFlux V b R=∑ i : I,actualMPOuterRadialFlux V (p i) (r i) := by
  let G : SpaceModel→ℝ := fun _=>1
  have ΔG (x : SpaceModel) : actualMPWrittenLaplacian G x=0 := by
    have Q (i : Ix3) : (fun y=>normCutSpatialPartial G y i)=fun _ : SpaceModel=>(0:ℝ) := by
      funext y
      rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).fderiv]
      rfl
    unfold actualMPWrittenLaplacian
    refine Finset.sum_eq_zero (fun i _=>?_ )
    rw [Q i,normCutSpatialPartial,fderiv_fun_const]
    rfl
  simpa only [G,actual_MP_constant_kernel_flux_is_potential_normal] using
    actual_MP_exact_faces_for_small_original_radii p b R δ R0 wide apart r r0 rδ G V
      contDiffOn_const V2 (fun x _=>ΔG x) ΔV

theorem actual_MP_outer_true_Green_face_vanishes_at_any_total_flux
    (V : SpaceModel→ℝ) (a : SpaceModel) (R : ℕ→ℝ) (c : ℝ)
    (Rp : ∀ n,0<R n) (Rinf : Tendsto R atTop atTop)
    (decay : ∀ ε : ℝ, (0 < ε) → ∃ T : ℝ, ∀ y : SpaceModel, (T ≤ ‖y‖) → abs (V y) ≤ ε)
    (Vint : ∀ n,Integrable (fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint a (R n) ang))
      (volume : Measure SpaceModel).toSphere)
    (Dint : ∀ n,Integrable (fun ang : GraphUnitSphere=>fderiv ℝ V (actualMPGreenSpherePoint a (R n) ang) ang.val)
      (volume : Measure SpaceModel).toSphere)
    (flux : ∀ n,actualMPOuterRadialFlux V a (R n)=c) :
    Tendsto (fun n=>actual_MP_spherical_flux (actualMPWrittenGreenCurrent (actualMPGreenKernel a) V) a (R n))
      atTop (𝓝 0) := by
  let μ := (volume : Measure SpaceModel).toSphere
  let area := 4*Real.pi
  have ap : 0<area := mul_pos (by norm_num) Real.pi_pos
  have areaEq : μ.real univ=area := actualNewton_sphere_area
  have Rv : Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Rinf
  have Vv : Tendsto (fun n=>∫ ang : GraphUnitSphere,V (actualMPGreenSpherePoint a (R n) ang) ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨T,E⟩ := decay (ε/(2*area)) (div_pos ep (mul_pos (by norm_num) ap))
    filter_upwards [Rinf.eventually_ge_atTop (T+‖a‖)] with n N
    let W := fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint a (R n) ang)
    have b (ang : GraphUnitSphere) : |W ang|≤ε/(2*area) :=
      E _ (actual_MP_sphere_uniform_escape a (R n) ang T (Rp n) N)
    rw [Real.dist_eq,sub_zero]
    calc
      _≤∫ ang,|W ang| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) W
      _≤∫ _ : GraphUnitSphere,ε/(2*area) ∂μ :=
        integral_mono_ae (Vint n).abs (integrable_const _) (Eventually.of_forall b)
      _<ε := by
        rw [integral_const,areaEq,smul_eq_mul]
        have K : area*(ε/(2*area))=ε/2 := by field_simp [ap.ne']
        rw [K]
        linarith
  have E (n : ℕ) : actual_MP_spherical_flux (actualMPWrittenGreenCurrent (actualMPGreenKernel a) V) a (R n)=
      (R n)⁻¹*c+∫ ang : GraphUnitSphere,V (actualMPGreenSpherePoint a (R n) ang) ∂μ := by
    rw [actual_MP_green_same_center_current V a _ (Rp n)]
    rw [actual_MP_Green_unsigned_outer_sphere_read V a (R n) (Rp n) (Vint n) (Dint n),flux n]
  simpa only [←E,zero_mul,zero_add] using (Rv.mul_const c).add Vv

#print axioms actual_MP_sphere_traces_of_local_field
#print axioms actual_MP_center_green_trace_tends_to_value
#print axioms actual_MP_outer_nominal_flux_constant_from_inner_faces
#print axioms actual_MP_outer_true_Green_face_vanishes_at_any_total_flux
end
end EMClassification.Tod3.Recovery

