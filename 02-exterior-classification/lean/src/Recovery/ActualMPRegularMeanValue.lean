import integration_tod3.RecoveryActualMPPositiveCharges
import integration_tod3.RecoveryActualMPCenterFlux

/-! Actual mean value identity at a regular point. Add that point
temporarily to the finite cut list; Green balance with every other
sphere fixed gives constant inward flux. Smoothness at this regular
center forces that flux to vanish, hence its real Euclidean means
equal the very same potential value. The radius is quantified with
the true distance from the original punctures. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_fixed_pack_one_flux_radius_invariant
    {I : Type*} [Fintype I] (p : I→SpaceModel) (b : SpaceModel) (R δ : ℝ)
    (R0 : 0<R) (d0 : 0<δ) (wide : ∀ i,dist (p i) b+2*δ < R)
    (apart : ∀ i j,i≠j→8*δ≤dist (p i) (p j))
    (G V : SpaceModel→ℝ)
    (G2 : ContDiffOn ℝ 2 G ((range p)ᶜ)) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔG : ∀ x∉range p,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0)
    (i : I) (r s : ℝ) (rp : 0 < r) (sp : 0 < s) (rδ : r≤δ) (sδ : s≤δ) :
    actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) (p i) r=
      actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) (p i) s := by
  classical
  let Rr := Function.update (fun _ : I=>δ) i r
  let Rs := Function.update (fun _ : I=>δ) i s
  have Rr0 (j : I) : 0 < Rr j := by by_cases h : j=i <;> simp [Rr,h,rp,d0]
  have Rs0 (j : I) : 0 < Rs j := by by_cases h : j=i <;> simp [Rs,h,sp,d0]
  have Rr1 (j : I) : Rr j≤δ := by by_cases h : j=i <;> simp [Rr,h,rδ]
  have Rs1 (j : I) : Rs j≤δ := by by_cases h : j=i <;> simp [Rs,h,sδ]
  let J := actualMPWrittenGreenCurrent G V
  have E := (actual_MP_exact_faces_for_small_original_radii p b R δ R0 wide apart Rr Rr0 Rr1
    G V G2 V2 ΔG ΔV).symm.trans (actual_MP_exact_faces_for_small_original_radii p b R δ R0
      wide apart Rs Rs0 Rs1 G V G2 V2 ΔG ΔV)
  change (∑ j : I,actual_MP_spherical_flux J (p j) (Rr j))=
    ∑ j : I,actual_MP_spherical_flux J (p j) (Rs j) at E
  have Z : (∑ j ∈ Finset.univ.erase i,actual_MP_spherical_flux J (p j) (Rr j))=
      ∑ j ∈ Finset.univ.erase i,actual_MP_spherical_flux J (p j) (Rs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h : j≠i := Finset.ne_of_mem_erase hj
    simp only [Rr,Rs,Function.update_of_ne h]
  have e₁ := Finset.sum_erase_add _ (fun j=>actual_MP_spherical_flux J (p j) (Rr j)) (Finset.mem_univ i)
  have e₂ := Finset.sum_erase_add _ (fun j=>actual_MP_spherical_flux J (p j) (Rs j)) (Finset.mem_univ i)
  rw [←e₁,←e₂,Z] at E
  simpa only [Rr,Rs,Function.update_self] using (add_left_cancel E)

theorem actual_MP_regular_spherical_mean_error
    (V : SpaceModel→ℝ) (a : SpaceModel) (VC : ContinuousAt V a) :
    ∀ (ε : ℝ), 0 < ε → ∃ (δ : ℝ), 0 < δ ∧ ∀ (r : ℝ), 0 < r → r < δ →
      Integrable (fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint a r ang))
        (volume : Measure SpaceModel).toSphere →
      |actualMPSphericalMean V a r-4*Real.pi*V a|≤ε := by
  let μ := (volume : Measure SpaceModel).toSphere
  let A := 4*Real.pi
  have ap : 0<A := mul_pos (by norm_num) Real.pi_pos
  intro ε e0
  obtain ⟨δ,δp,H⟩ := Metric.continuousAt_iff.mp VC (ε/A) (div_pos e0 ap)
  refine ⟨δ,δp,?_⟩
  intro r rp rd VI
  let F := fun ang : GraphUnitSphere=>V (actualMPGreenSpherePoint a r ang)
  let Q := fun ang=>F ang-V a
  have QI : Integrable Q μ := VI.sub (integrable_const _)
  have D : actualMPSphericalMean V a r-A*V a = ∫ ang,Q ang ∂μ := by
    unfold actualMPSphericalMean
    rw [integral_sub VI (integrable_const _),integral_const,actualNewton_sphere_area,smul_eq_mul]
  have b (ang : GraphUnitSphere) : |Q ang|≤ε/A := by
    have sla := actual_MP_sphere_ray_dist a r ang
    rw [abs_of_pos rp] at sla
    exact (show dist (F ang) (V a)<ε/A from H (sla.symm ▸ rd)).le
  rw [D]
  calc
    _≤∫ ang,|Q ang| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) Q
    _≤∫ _ : GraphUnitSphere,ε/A ∂μ := integral_mono_ae QI.abs (integrable_const _) (Eventually.of_forall b)
    _=_ := by rw [integral_const,actualNewton_sphere_area,smul_eq_mul]; change A*(ε/A)=ε; field_simp [ap.ne']

theorem actual_MP_mean_value_at_regular_center_with_quantified_radius
    {I : Type*} [Fintype I] (p : I→SpaceModel) (a : SpaceModel) (δ : ℝ) (d0 : 0<δ)
    (apart : ∀ i j,i≠j→8*δ≤dist (p i) (p j))
    (toCenter : ∀ i,8*δ≤dist (p i) a)
    (V : SpaceModel→ℝ) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0) :
    ∀ r∈Ioo (0:ℝ) δ,actualMPSphericalMean V a r=4*Real.pi*V a := by
  classical
  let q : Option I→SpaceModel := fun i=>i.elim a p
  have opens : IsOpen ((range p)ᶜ) := (finite_range p).isClosed.isOpen_compl
  have ac : a∈(range p)ᶜ := by
    rintro ⟨i,e⟩
    have d := toCenter i
    rw [e,dist_self] at d
    linarith only [d,d0]
  have Va : ContDiffAt ℝ 2 V a := (V2 a ac).contDiffAt (opens.mem_nhds ac)
  have sep (i j : Option I) (h : i≠j) : 8*δ≤dist (q i) (q j) := by
    cases i <;> cases j
    · exact False.elim (h rfl)
    · rw [dist_comm]; exact toCenter _
    · exact toCenter _
    · exact apart _ _ (fun e=>h (congrArg some e))
  have sub : (range q)ᶜ⊆(range p)ᶜ := fun _ h ⟨i,e⟩=>h ⟨some i,e⟩
  let G : SpaceModel→ℝ := fun _=>1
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
  obtain ⟨L,hL⟩ := (finite_range (fun i=>q i-a)).isCompact.isBounded.exists_norm_le
  let R := max L 0+2*δ+1
  have R0 : 0<R := by unfold R; linarith only [d0,le_max_right L 0]
  have far (i : Option I) : dist (q i) a+2*δ < R := by
    have H := (hL (q i-a) ⟨i,rfl⟩).trans (le_max_left L 0)
    rw [dist_eq_norm]
    unfold R
    linarith only [H]
  have constant (r s : ℝ) (rp : 0 < r) (sp : 0 < s) (rδ : r≤δ) (sδ : s≤δ) :
      actualMPOuterRadialFlux V a r=actualMPOuterRadialFlux V a s := by
    have E := actual_MP_fixed_pack_one_flux_radius_invariant q a R δ R0 d0 far sep G V
      contDiffOn_const (V2.mono sub) (fun x _=>G0 x)
      (fun x h=>ΔV x (sub h)) none r s rp sp rδ sδ
    change actual_MP_spherical_flux (actualMPWrittenGreenCurrent (fun _=>1) V) a r=
      actual_MP_spherical_flux (actualMPWrittenGreenCurrent (fun _=>1) V) a s at E
    simpa only [actual_MP_constant_kernel_flux_is_potential_normal] using E
  obtain ⟨d,d1,C,C0,price⟩ := actual_MP_radial_flux_near_decomposed_pole a 0 V V
    (Va.of_le (by norm_num)) (Eventually.of_forall (fun y=>by simp))
  let c := actualMPOuterRadialFlux V a (δ/2)
  have zero : c=0 := by
    have E : ∀ᶠ r in 𝓝[>] (0:ℝ),0<r ∧ r<min δ d := by
      have g : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ) := self_mem_nhdsWithin
      have b : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Iio (min δ d) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min d0 d1))
      exact g.and b
    have T : Tendsto (fun r : ℝ=>4*Real.pi*C*r^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have U : Continuous (fun r : ℝ=>4*Real.pi*C*r^2) := continuous_const.mul (continuous_id.pow 2)
      have h := ((U.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ)))
      change Tendsto (fun r : ℝ=>4*Real.pi*C*r^2) (𝓝[>] (0:ℝ))
        (𝓝 (4*Real.pi*C*(0:ℝ)^2)) at h
      simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using h
    have E' : ∀ᶠ r in 𝓝[>] (0:ℝ),|c|≤4*Real.pi*C*r^2 := E.mono (fun r h=>by
      have c0 : actualMPOuterRadialFlux V a r=c :=
        constant r (δ/2) h.1 (by positivity) (h.2.le.trans (min_le_left _ _)) (by linarith)
      have Z := price r h.1 (h.2.trans_le (min_le_right _ _))
      simpa only [c0,mul_zero,sub_zero] using Z)
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto T E') (abs_nonneg _))
  have Z (r : ℝ) (hr : r∈Ioo (0:ℝ) δ) : actualMPOuterRadialFlux V a r=0 :=
    (constant r (δ/2) hr.1 (by positivity) hr.2.le (by linarith)).trans zero
  have inO (r : ℝ) (rt : r<δ) (r0 : 0≤r) (ang : GraphUnitSphere) :
      actualMPGreenSpherePoint a r ang∈(range p)ᶜ := by
    rintro ⟨i,e⟩
    have F := actual_MP_sphere_ray_dist a r ang
    rw [←e,abs_of_nonneg r0] at F
    linarith only [toCenter i,F,rt,d0]
  have deriv (r : ℝ) (hr : r∈Ioo (0:ℝ) δ) : HasDerivAt (actualMPSphericalMean V a) (0/r^2) r := by
    have E := actual_MP_spherical_mean_derivative_from_real_annulus V a _ opens (V2.of_le (by norm_num))
      (r/2) ((r+δ)/2) r (by linarith only [hr.1])
      (by change r/2<r ∧ r<(r+δ)/2; constructor <;> linarith [hr.1,hr.2])
      (fun t ht ang=>inO t (by linarith [ht.2,hr.2]) (by linarith [ht.1,hr.1]) ang)
    rwa [Z r hr] at E
  obtain ⟨A,HA⟩ := actual_MP_spherical_mean_constant_flux_solution V a δ 0 d0 deriv
  have eq : A=4*Real.pi*V a := by
    by_contra h
    let ε := |A-4*Real.pi*V a|/2
    have ep : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    obtain ⟨η,ηp,price⟩ := actual_MP_regular_spherical_mean_error V a (Va.continuousAt) ε ep
    let r := min δ η/2
    have r0 : 0<r := div_pos (lt_min d0 ηp) (by norm_num)
    have rs : r<δ := by have H := min_le_left δ η; unfold r; linarith
    have rt : r<η := by have H := min_le_right δ η; unfold r; linarith
    let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
    let F := fun ang : GraphUnitSphere=>actualMPGreenSpherePoint a r ang
    have Fc : Continuous F :=
      (show Continuous (fun _ : GraphUnitSphere=>a) from continuous_const).add
        ((show Continuous (fun _ : GraphUnitSphere=>r) from continuous_const).smul continuous_subtype_val)
    have Vc : Continuous (V ∘ F) := by
      rw [←continuousOn_univ]
      exact V2.continuousOn.comp Fc.continuousOn (fun ang _=>inO r rs r0.le ang)
    have I : Integrable (V ∘ F) (volume : Measure SpaceModel).toSphere :=
      Vc.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    have t := price r r0 rt I
    rw [HA r ⟨r0,rs⟩,zero_div,sub_zero] at t
    unfold ε at t ep
    linarith only [t,ep]
  intro r hr
  rw [HA r hr,zero_div,sub_zero,eq]

#print axioms actual_MP_fixed_pack_one_flux_radius_invariant
#print axioms actual_MP_regular_spherical_mean_error
#print axioms actual_MP_mean_value_at_regular_center_with_quantified_radius
end
end EMClassification.Tod3.Recovery
