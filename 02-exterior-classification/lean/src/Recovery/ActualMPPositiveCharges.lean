import integration_tod3.RecoveryActualMPSphericalMean
import integration_tod3.RecoveryActualGreenKernelNative

/-! The genuine small-sphere flux of the same positive harmonic
potential supplies its inner monopole coefficient. The coefficient
is positive because the actual potential diverges uniformly at
the puncture; a sign or a charge is not supplied to this argument. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_constant_kernel_flux_is_potential_normal
    (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) :
    actual_MP_spherical_flux (actualMPWrittenGreenCurrent (fun _=>1) V) a r=
      actualMPOuterRadialFlux V a r := by
  unfold actual_MP_spherical_flux actualMPOuterRadialFlux
  apply integral_congr_ae
  exact Eventually.of_forall (fun ang=>by
    have no (x : SpaceModel) (i : Ix3) : normCutSpatialPartial (fun _ : SpaceModel=>(1:ℝ)) x i=0 := by
      rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]
      rfl
    simp only [actualMPNormalSphereRead,actualMPWrittenGreenCurrent,no,one_mul,mul_zero,sub_zero,
      actual_MP_cartesian_radial_derivative])

theorem actual_MP_spherical_mean_positive_pole_sign
    (V : SpaceModel→ℝ) (a : SpaceModel) (D A c : ℝ) (D0 : 0<D)
    (Vinf : Tendsto V (𝓝[({a}ᶜ : Set SpaceModel)] a) atTop)
    (Vint : ∀ r∈Ioo (0:ℝ) D,Integrable (fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint a r ang))
      (volume : Measure SpaceModel).toSphere)
    (mean : ∀ r∈Ioo (0:ℝ) D,actualMPSphericalMean V a r=A-c/r) :
    c<0 := by
  by_contra! h
  let B := (|A|+1)/(4*Real.pi)
  have P : ∀ᶠ y in 𝓝[({a}ᶜ : Set SpaceModel)] a,B≤V y := Vinf.eventually_ge_atTop B
  obtain ⟨ε,ep,near⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp P)
  let r := min ε D/2
  have r0 : 0<r := div_pos (lt_min ep D0) (by norm_num)
  have re : r<ε := by
    have H := min_le_left ε D
    unfold r
    linarith
  have rd : r<D := by
    have H := min_le_right ε D
    unfold r
    linarith
  have bound (ang : GraphUnitSphere) : B≤V (actualMPGreenSpherePoint a r ang) := by
    have d := actual_MP_sphere_ray_dist a r ang
    rw [abs_of_pos r0] at d
    refine near (d.symm ▸ re) ?_
    intro e
    change actualMPGreenSpherePoint a r ang=a at e
    rw [e,dist_self] at d
    exact r0.ne' d.symm
  let μ := (volume : Measure SpaceModel).toSphere
  have E := integral_mono_ae (μ:=μ) (integrable_const B) (Vint r ⟨r0,rd⟩)
    (Eventually.of_forall bound)
  have E' : 4*Real.pi*B≤A-c/r := by
    change (∫ _ : GraphUnitSphere,B ∂μ)≤actualMPSphericalMean V a r at E
    rwa [integral_const,actualNewton_sphere_area,smul_eq_mul,mean r ⟨r0,rd⟩] at E
  have eB : 4*Real.pi*B=|A|+1 := by
    unfold B
    field_simp [Real.pi_ne_zero]
  rw [eB] at E'
  linarith only [le_abs_self A,div_nonneg h r0.le,E']

theorem actual_MP_true_inner_charges_from_same_harmonic_function
    {I : Type*} [Fintype I] (p : I→SpaceModel) (inj : Function.Injective p)
    (V : SpaceModel→ℝ) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0)
    (endV : ∀ i,Tendsto V (𝓝[({p i}ᶜ : Set SpaceModel)] (p i)) atTop) :
    ∃ δ > 0,∃ (m A : I→ℝ),(∀ i,0 < m i) ∧
      ∀ (i : I) (r : ℝ), 0 < r → r < δ →
        actualMPOuterRadialFlux V (p i) r= -4*Real.pi*m i ∧
        actualMPSphericalMean V (p i) r=A i+(4*Real.pi*m i)/r := by
  classical
  let G : SpaceModel→ℝ := fun _=>1
  have g : ContDiffOn ℝ 2 G ((range p)ᶜ) := contDiffOn_const
  have G0 (x : SpaceModel) : actualMPWrittenLaplacian G x=0 := by
    have D (i : Ix3) : (fun y=>normCutSpatialPartial G y i)=(fun _ : SpaceModel=>(0:ℝ)) := by
      funext y
      rw [normCutSpatialPartial,show fderiv ℝ G y=0 from (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).fderiv]
      rfl
    unfold actualMPWrittenLaplacian
    refine Finset.sum_eq_zero (fun i _=>?_ )
    rw [D i]
    rw [normCutSpatialPartial,fderiv_fun_const]
    rfl
  obtain ⟨d,d0,flux⟩ := actual_MP_individual_true_center_flux_constant_small p inj G V g V2
    (fun x _=>G0 x) ΔV
  obtain ⟨e,e0,distances⟩ := actual_MP_finite_center_separation p inj
  let δ := min d e
  have δ0 : 0<δ := lt_min d0 e0
  have O : IsOpen ((range p)ᶜ) := (finite_range p).isClosed.isOpen_compl
  have cut (i : I) (r : ℝ) (r0 : 0<r) (hr : r<δ) (ang : GraphUnitSphere) :
      actualMPGreenSpherePoint (p i) r ang∈(range p)ᶜ := by
    rintro ⟨j,h⟩
    have R := actual_MP_sphere_ray_dist (p i) r ang
    rw [abs_of_pos r0,←h] at R
    by_cases J : j=i
    · subst j
      rw [dist_self] at R
      exact r0.ne' R.symm
    · have bad := distances j i J
      have small : r<e := hr.trans_le (min_le_right _ _)
      linarith only [bad,R,small,e0]
  let C := fun i=>actualMPOuterRadialFlux V (p i) (δ/2)
  have f (i : I) (r : ℝ) (r0 : 0<r) (hr : r<δ) :
      actualMPOuterRadialFlux V (p i) r=C i := by
    have R := flux i r (δ/2) r0 (div_pos δ0 (by norm_num))
      (hr.le.trans (min_le_left _ _)) (by
        have z := min_le_left d e
        unfold δ
        linarith only [z,δ0])
    change actual_MP_spherical_flux (actualMPWrittenGreenCurrent (fun _=>1) V) (p i) r=
      actual_MP_spherical_flux (actualMPWrittenGreenCurrent (fun _=>1) V) (p i) (δ/2) at R
    simpa only [actual_MP_constant_kernel_flux_is_potential_normal] using R
  have D (i : I) (r : ℝ) (hr : r∈Ioo (0:ℝ) δ) :
      HasDerivAt (actualMPSphericalMean V (p i)) (C i/r^2) r := by
    let u := r/2
    let v := (r+δ)/2
    have U0 : 0<u := div_pos hr.1 (by norm_num)
    have rr : r∈Ioo u v := by change r/2<r ∧ r<(r+δ)/2; constructor <;> linarith [hr.1,hr.2]
    have Vδ : v<δ := by unfold v; linarith [hr.2]
    have sd : ∀ t∈Icc u v,∀ ang : GraphUnitSphere,actualMPGreenSpherePoint (p i) t ang∈(range p)ᶜ :=
      fun t ht=>cut i t (U0.trans_le ht.1) (ht.2.trans_lt Vδ)
    have q := actual_MP_spherical_mean_derivative_from_real_annulus V (p i) _ O
      (V2.of_le (by norm_num)) u v r U0 rr sd
    rwa [f i r hr.1 hr.2] at q
  choose A HA using fun i=>actual_MP_spherical_mean_constant_flux_solution V (p i) δ (C i) δ0 (D i)
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  have cneg (i : I) : C i<0 := by
    refine actual_MP_spherical_mean_positive_pole_sign V (p i) δ (A i) (C i) δ0 (endV i) ?_ (HA i)
    intro r hr
    let f := fun ang : GraphUnitSphere=>actualMPGreenSpherePoint (p i) r ang
    have fc : Continuous f :=
      (show Continuous (fun _ : GraphUnitSphere=>p i) from continuous_const).add
        ((show Continuous (fun _ : GraphUnitSphere=>r) from continuous_const).smul continuous_subtype_val)
    have W : Continuous (V ∘ f) := by
      rw [←continuousOn_univ]
      exact V2.continuousOn.comp fc.continuousOn (fun ang _=>cut i r hr.1 hr.2 ang)
    exact W.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  let m := fun i=>(-(C i))/(4*Real.pi)
  have area : 0<4*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have me (i : I) : 4*Real.pi*m i= -(C i) := by unfold m; field_simp [area.ne']
  refine ⟨δ,δ0,m,A,fun i=>div_pos (neg_pos.mpr (cneg i)) area,?_⟩
  intro i r r0 hr
  have F := f i r r0 hr
  have H := HA i r ⟨r0,hr⟩
  constructor
  · rw [F]
    linarith only [me i]
  · rw [H,me,neg_div,sub_eq_add_neg]

#print axioms actual_MP_constant_kernel_flux_is_potential_normal
#print axioms actual_MP_spherical_mean_positive_pole_sign
#print axioms actual_MP_true_inner_charges_from_same_harmonic_function
end
end EMClassification.Tod3.Recovery
