import integration_tod3.RecoveryActualGreenKernelNative
import integration_tod3.PhysicalMPHodge

/-! In the same developed chart the actual Coulomb coefficient is
the electric charge of the real MP field. The other centers give a
regular first jet at this center, so their real sphere flux tends
to zero. The singular contribution uses the actual 4π area and
the C30R physical orientation sign. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 480000 in
theorem actual_MP_radial_flux_near_decomposed_pole
    (a : SpaceModel) (m : ℝ) (V W : SpaceModel→ℝ)
    (Ws : ContDiffAt ℝ 1 W a)
    (ident : ∀ᶠ y in 𝓝[({a}ᶜ : Set SpaceModel)] a,V y=m*actualMPGreenKernel a y+W y) :
    ∃ δ > 0,∃ C ≥ 0,∀ r : ℝ, 0 < r → r < δ →
      |actualMPOuterRadialFlux V a r-(-4*Real.pi*m)|≤4*Real.pi*C*r^2 := by
  let μ := (volume : Measure SpaceModel).toSphere
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  have wd := (Ws.fderiv_right (m:=0) (by norm_num)).continuousAt
  obtain ⟨ε,ep,eh⟩ := Metric.continuousAt_iff.mp wd 1 zero_lt_one
  let C := ‖fderiv ℝ W a‖+1
  have Cp : 0≤C := add_nonneg (norm_nonneg _) zero_le_one
  have NI : ∀ᶠ y in 𝓝 a,y∈({a}ᶜ : Set SpaceModel)→V y=m*actualMPGreenKernel a y+W y :=
    eventually_nhdsWithin_iff.mp ident
  obtain ⟨δ,δp,Ds⟩ := Metric.eventually_nhds_iff.mp NI
  have wnear : ∀ᶠ y in 𝓝 a,ContDiffAt ℝ 1 W y := Ws.eventually (by simp)
  obtain ⟨εw,εwp,hw⟩ := Metric.eventually_nhds_iff.mp wnear
  let d := min δ (min ε εw)
  have dp : 0<d := lt_min δp (lt_min ep εwp)
  refine ⟨d,dp,C,Cp,?_⟩
  intro r rp rd
  let f := fun ang : GraphUnitSphere=>actualMPGreenSpherePoint a r ang
  have fc : Continuous f :=
    (show Continuous (fun _ : GraphUnitSphere=>a) from continuous_const).add
      ((show Continuous (fun _ : GraphUnitSphere=>r) from continuous_const).smul continuous_subtype_val)
  have rδ : r<δ := rd.trans_le (min_le_left _ _)
  have rε : r<ε := (rd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have rw' : r<εw := (rd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have dx (ang : GraphUnitSphere) : dist (f ang) a=r := by
    change dist (actualMPGreenSpherePoint a r ang) a=r
    rw [actual_MP_sphere_ray_dist,abs_of_pos rp]
  have na (ang : GraphUnitSphere) : f ang≠a := by
    intro t
    have E := dx ang
    rw [t,dist_self] at E
    exact rp.ne' E.symm
  have H (ang : GraphUnitSphere) :
      fderiv ℝ V (f ang) ang.val=m*(-(r^2)⁻¹)+fderiv ℝ W (f ang) ang.val := by
    let y := f ang
    have B : ∀ᶠ v in 𝓝 y,v∈ball a δ :=
      isOpen_ball.eventually_mem (by rw [mem_ball,dx]; exact rδ)
    have N : ∀ᶠ v in 𝓝 y,v∈({a}ᶜ : Set SpaceModel) :=
      isClosed_singleton.isOpen_compl.eventually_mem (na ang)
    have E : V=ᶠ[𝓝 y](fun z=>m*actualMPGreenKernel a z+W z) :=
      (B.and N).mono (fun z hz=>Ds (y:=z) (show dist z a<δ from hz.1) hz.2)
    have X := (actual_MP_kernel_local_contDiff a y (na ang)).differentiableAt (by simp)
    have wd' := (hw (y:=y) (by change dist (f ang) a<εw; rw [dx]; exact rw')).differentiableAt one_ne_zero
    have F : HasDerivAt (fun s=>actualMPGreenSpherePoint a s ang) ang.val r := by
      have q := (hasDerivAt_const r a).add ((hasDerivAt_id r).smul_const ang.val)
      have sha : (fun _ : ℝ=>a)+(fun s=>id s • ang.val)=(fun s=>actualMPGreenSpherePoint a s ang) := rfl
      rwa [sha,one_smul,zero_add] at q
    have z := (X.hasFDerivAt.comp_hasDerivAt r F).deriv
    change deriv (fun s=>actualMPGreenKernel a (actualMPGreenSpherePoint a s ang)) r=_ at z
    have h := ((X.hasFDerivAt.const_mul m).add wd'.hasFDerivAt).fderiv
    change fderiv ℝ (fun z=>m*actualMPGreenKernel a z+W z) y=_ at h
    rw [E.fderiv_eq,h,add_apply,smul_apply,smul_eq_mul,←z,
      actual_MP_Green_kernel_radial_derivative a r ang rp]
  let Q := fun ang : GraphUnitSphere=>r^2*fderiv ℝ W (f ang) ang.val
  have qc : Continuous Q := by
    have R : Continuous (fderiv ℝ W ∘ f) := continuous_iff_continuousAt.mpr fun ang=>
      ((hw (y:=f ang) (by rw [dx]; exact rw')).fderiv_right (m:=0) (by norm_num)).continuousAt.comp fc.continuousAt
    exact continuous_const.mul (R.clm_apply continuous_subtype_val)
  have QI : Integrable Q μ := qc.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have G : (fun ang : GraphUnitSphere=>r^2*fderiv ℝ V (f ang) ang.val)=(fun ang=> -m+Q ang) := by
    funext ang
    rw [H]
    unfold Q
    have z : r^2*(m*(-(r^2)⁻¹)+fderiv ℝ W (f ang) ang.val)=
      -m+r^2*fderiv ℝ W (f ang) ang.val := by field_simp [rp.ne']
    exact z
  have area := actualNewton_sphere_area
  unfold actualMPOuterRadialFlux
  change |(∫ ang : GraphUnitSphere,r^2*fderiv ℝ V (f ang) ang.val ∂μ)-(-4*Real.pi*m)|≤_
  rw [G,integral_add (integrable_const _) QI,integral_const,area,smul_eq_mul]
  have A : 4*Real.pi*(-m)+(∫ ang,Q ang ∂μ)-(-4*Real.pi*m)=∫ ang,Q ang ∂μ := by ring
  rw [A]
  have b (ang : GraphUnitSphere) : |Q ang|≤C*r^2 := by
    have v := eh (show dist (f ang) a<ε by rw [dx]; exact rε)
    let Df := fderiv ℝ W (f ang)
    let Da := fderiv ℝ W a
    have P : ‖Df‖≤‖Df-Da‖+‖Da‖ := by
      have H := norm_add_le (Df-Da) Da
      rwa [sub_add_cancel] at H
    have ev : ‖Df-Da‖<1 := by simpa only [dist_eq_norm] using v
    have k : ‖Df‖≤C := by unfold C; change ‖Df‖≤‖Da‖+1; linarith only [P,ev]
    have l : ‖Df ang.val‖≤C := by
      refine (Df.le_opNorm ang.val).trans ?_
      rw [actual_MP_sphere_ray_unit,mul_one]
      exact k
    change |r^2*Df ang.val|≤C*r^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg r),←Real.norm_eq_abs,mul_comm C]
    exact mul_le_mul_of_nonneg_left l (sq_nonneg r)
  calc
    _≤∫ ang,|Q ang| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) Q
    _≤∫ _ : GraphUnitSphere,C*r^2 ∂μ := integral_mono_ae QI.abs (integrable_const _) (Eventually.of_forall b)
    _=_ := by rw [integral_const,area,smul_eq_mul]; ring

#print axioms actual_MP_radial_flux_near_decomposed_pole
end
end EMClassification.Tod3.Recovery
