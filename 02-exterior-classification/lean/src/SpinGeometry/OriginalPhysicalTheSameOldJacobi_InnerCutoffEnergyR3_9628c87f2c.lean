import C30RSeatSpin.OriginalPhysicalTheMonotoneLapseGateReadsTheTrueOriginalOuterFluxByCompactAtlasStokes
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredOldLapseAndItsOriginalCountedEndTracesPayTheWholeOriginalProjectiveGap
import integration_tod3.RestActualAtlasSameOuterFlux

/-! The original cofinal maximal graph itself pays positive ADM mass.
Only the actual uniform inner lapse traces and the actual compact cores
are needed here: cut the true Jacobi current by its own lapse, not an
independently priced inner spatial cutoff.  The outer current and the
ADM coefficient still come from the identical harmonic Cartesian book. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery ChartCovariance SwitchedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Y" => OrbitSpace H.flow H.outside

theorem the_same_original_old_maximal_graph_pays_positive_ADM_mass_and_the_DOC_lapse_gap_from_its_actual_end_traces_without_an_inner_energy_price
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Y→ℝ}
    {k : OpenPartialHomeomorph Y SpaceModel} (K : RestMassActualOneGraphNativeADMBook H τ D u k)
    {I : Type*} [Fintype I] {C : I→Type*} [∀i,TopologicalSpace (C i)]
    (J : ∀i,OpenPartialHomeomorph Y (ℝ×C i)) (d : I→ℝ)
    (target : ∀i,(J i).target=Ioi (d i) ×ˢ (univ : Set (C i)))
    (i₀ : I) (y₀ : C i₀) :
    let T : Option I→ℕ→Set Y := fun
      | none,n=>{q | q∈k.source ∧ Real.exp (n:ℝ)<‖k q‖}
      | some i,n=>{q | q∈(J i).source ∧ (n:ℝ)<((J i) q).1}
    (∀ᶠ n in atTop,IsCompact (⋃ i,T i n)ᶜ) →
    (∀(i:I) (ε:ℝ),0<ε→∃c:ℝ,∀q∈(J i).source,c<((J i) q).1→K.N q<ε) →
    0<D.sameADMMass ∧ ∀q:Y,0<K.N q ∧ K.N q<1 := by
  classical
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : Nonempty Y := ⟨K.p⟩
  let _ : SecondCountableTopology Y := H.actualOutsideOrbitSecondCountable
  let _ : ChartedSpace SpaceModel Y := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Y := H.actualOrbitIsManifold
  let _ : T2Space Y := H.actualOutsideOrbitT2
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=Y)
  let _ : SigmaCompactSpace Y := inferInstance
  let _ : NormalSpace Y := inferInstance
  let _ : PreconnectedSpace Y :=
    ⟨kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H⟩
  intro T compact inner
  have strict :=
    the_same_original_old_ADM_and_inner_lapse_traces_on_the_genuine_counted_collar_roster_make_its_own_measured_lapse_strictly_between_zero_and_one
      D K J d target i₀ y₀ compact inner
  refine ⟨?_,strict⟩
  let A := K.atlas
  let N := K.N
  let Q := K.Q
  let dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  let S₀ := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q K.foliation dim
  let W := restMassActualOriginalLapseJacobiDivergence A N Q K.foliation dim
  let E := restMassActualAtlasLapseEnergy A N Q
  have hp := rest_mass_actual_original_atlas_metric_positive_produced A N Q K.foliation
  have E0 := rest_mass_atlas_lapse_energy_nonnegative A N Q S₀.1 S₀.2.1 S₀.2.2.1 hp
  have NC := rest_mass_actual_written_lapse_continuous A N S₀.1
  have φcompat (v : Y→ℝ) (h : ContMDiff CutModel RModel ∞ v) :
      restActualSpatialWrittenSmooth A v := by
    intro p
    exact contMDiffOn_iff_contDiffOn.mp ((h.contMDiffOn (s:=Set.univ)).comp
      (K.smoothCharts.2 p) (fun _ _=>Set.mem_univ _))
  have some : ∃ p:Y,0<E p := by
    by_contra! bad
    have ez (p:Y) : E p=0 := le_antisymm (bad p) (E0 p)
    have dz (p:Y) (x:SpaceModel) (hx:x∈(A.chart p).target) :
        normCutSpatialPartial (N ∘ (A.chart p).symm) x=0 := by
      let e := A.chart p
      let y := e.symm x
      have pay := rest_mass_actual_atlas_lapse_energy_reads_native A N Q S₀.1 p y
        (e.map_target hx) (K.Npositive y)
      change E y=restMassNativeLapseEnergy (A.metric p) (N ∘ e.symm) (Q ∘ e.symm) (e y) at pay
      rw [ez y,e.right_inv hx] at pay
      exact (rest_mass_original_lapse_zero_energy_removes_gradient_and_Jacobi _ _ _ _
        ((K.foliation p).actual_inverse_elliptic x hx).2
        (K.Npositive y) (K.Qnonnegative y) pay.symm).1
    let axis : GraphUnitSphere := ⟨endUnitAxis 0,by
      apply Metric.mem_sphere.mpr
      rw [dist_zero_right,norm_original_end_axis_unit]⟩
    let o (n:ℕ) := k.symm (restActualFarSpherePoint (n:ℝ) axis)
    have out : Tendsto (fun n=>N (o n)) atTop (𝓝 1) :=
      (the_same_actual_old_Jacobi_lapse_tends_to_one_on_every_true_moving_sphere_of_its_original_harmonic_ADM_chart
        D K (fun _=>axis)).comp tendsto_natCast_atTop_atTop
    have constant := rest_mass_actual_lapse_zero_gradient_and_same_outer_limit A N S₀.1 dz o out
    have bad := (strict K.p).2
    change N K.p<1 at bad
    rw [constant K.p] at bad
    exact (lt_irrefl _ bad)
  obtain ⟨p,hpE⟩ := some
  let a := N p/4
  let b := N p/2
  have ap : 0<a := by dsimp [a]; exact div_pos (K.Npositive p) (by norm_num)
  have ab : a<b := by dsimp [a,b]; linarith only [K.Npositive p]
  have bp : b≤N p := by dsimp [b]; linarith only [K.Npositive p]
  have b1 : b<1 := bp.trans_lt (strict p).2
  let φ := actualMPRadialRise a b
  let g := φ ∘ N
  have φs : ContDiff ℝ ∞ φ := actual_MP_rise_smooth a b
  have gs : restActualSpatialWrittenSmooth A g := fun x=>φs.comp_contDiffOn (S₀.1 x)
  have φm : Monotone φ := actual_MP_rise_mono a b ab
  have g0 (x : Y) : 0≤g x := by
    have h := φm (min_le_right a (N x))
    change φ (min a (N x))≤g x at h
    change actualMPRadialRise a b (min a (N x))≤g x at h
    rwa [actual_MP_rise_zero a b _ ab (min_le_left _ _)] at h
  have WN (x : Y) : 0≤W.pairing N x := by
    let e := A.chart x
    let z := e x
    let v := restMassActualAtlasCotangent A N x
    have same := rest_mass_actual_atlas_lapse_pairing_same_inverse A N Q S₀.1
      (rest_mass_actual_original_atlas_lapse_force_continuous A N Q K.foliation dim)
      S₀.2.1 (fun p y hy=>(K.foliation p).actual_induced_metric_symmetric y hy) S₀.2.2.2 N x
    change W.pairing N x=N x*restMassNativeLapseInversePair (A.metric x z)⁻¹ v v at same
    rw [same]
    have E : restMassNativeLapseInversePair (A.metric x z)⁻¹ v v=spinPhysicalQuadratic (A.metric x z)⁻¹ v := by
      unfold restMassNativeLapseInversePair spinPhysicalQuadratic
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
    rw [E]
    apply mul_nonneg (K.Npositive x).le
    by_cases h:v=0
    · rw [h]; simp [spinPhysicalQuadratic]
    · exact (((K.foliation x).actual_inverse_elliptic z (e.map_source (A.memSource x))).2 v h).le
  have gpair (x : Y) : 0≤W.pairing g x := by
    let e := A.chart x
    let z := e x
    let v := N ∘ e.symm
    have h : z∈e.target := e.map_source (A.memSource x)
    have vd := (((S₀.1 x) z h).contDiffAt (e.open_target.mem_nhds h)).differentiableAt (by simp)
    have fd := (φs.differentiable (by simp) (v z)).hasDerivAt
    have J := (fd.comp_hasFDerivAt z vd.hasFDerivAt).fderiv
    change 0≤fderiv ℝ (φ ∘ v) z (W.vector x z)
    rw [J,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_nonneg φm.deriv_nonneg (WN x)
  obtain ⟨R₀,Rone,near⟩ := the_same_old_physical_ADM_Jacobi_lapse_has_its_uniform_unit_trace_on_the_whole_untrimmed_harmonic_tail
    D K (1-b) (sub_pos.mpr b1)
  let R := max R₀ K.late.R
  let e := A.chart K.p
  have eK : e=k := K.chartEq
  have done (q:Y) (qs:q∈e.source) (qr:R<‖e q‖) : g q=1 := by
    have u := near (e q) ((le_max_left _ _).trans_lt qr)
    have qe : k.symm (e q)=q :=
      (congrArg (fun p : OpenPartialHomeomorph Y SpaceModel=>p.symm (e q)) eK).symm.trans (e.left_inv qs)
    rw [qe] at u
    have h : b≤N q := by linarith only [(abs_lt.mp u).1]
    exact actual_MP_rise_one a b _ ab h
  let F := restMassWrittenAtlasDensityCurrent A N K.p
  have smooth (p x:Y) (hx:x∈(A.chart p).source∩e.source) :
      ContDiffAt ℝ ∞ (A.transition p K.p) (A.chart p x) :=
    rest_mass_actual_native_chart_transition_cinfty _ _ x hx (K.smoothCharts.2 p) (K.smoothCharts.1 K.p)
  have tail : restActualExteriorOpen R⊆e.target := by
    intro y h
    change R<‖y‖ at h
    apply K.endChart
    change K.late.R<‖y‖
    exact (le_max_right _ _).trans_lt h
  have FC (i:Ix3) : ContinuousOn (F i) (restActualExteriorOpen R) := by
    let proj : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have DC : ContinuousOn (fun y=>W.vector K.p y i) e.target :=
      ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>proj) e.target).clm_apply
        (W.smooth K.p)).continuousOn
    exact ((A.chartDensity_continuousOn K.p).mul DC).mono tail
  have flux : Tendsto (restActualExteriorAngularFlux F) atTop (𝓝 (4*Real.pi*D.sameADMMass)) :=
    K.flux.congr' (rest_mass_actual_spherical_flux_respects_eventual_end_chart
      F (restMassNativeLapseDensityCurrent K.late.h K.late.N) K.late.R
      (fun y hy i=>rest_mass_atlas_current_reads_same_actual_written_lapse A N K.p
        K.late.h K.late.N K.late.R K.sameMetric K.sameLapse y hy i)).symm
  obtain ⟨χ,U,f,r,rR,Udeep,χzero,Uclosed,Uoff,χs,χrange,χmono,χcover,χI,χF,lim⟩ :=
    rest_mass_actual_outer_flux_exhaustion_keeps_geometric_deep_tail W K.p smooth R
      (4*Real.pi*D.sameADMMass) F FC tail (fun t h=>K.closedTail t ((le_max_right _ _).trans_lt h))
      (fun _ _ _=>rfl) flux
  have χread (n:ℕ) (q:Y) : g q=1 ∨ W.pairing (χ n) q=0 := by
    by_cases h:q∈U n
    · exact Or.inl (done q (Udeep n h).1 (Udeep n h).2)
    · have he : ∀ᶠ y in 𝓝 q,y∉U n := (Uclosed n).isOpen_compl.mem_nhds h
      exact Or.inr (W.pairing_zero_of_locally_constant (χ n) q 1
        (he.mono (fun y hy=>Uoff n y hy)))
  choose c hc using (fun i:I=>inner i a ap)
  choose j hj using (fun i:I=>exists_nat_gt (c i))
  obtain ⟨m,hm⟩ := eventually_atTop.1 compact
  choose ℓ hℓ using (fun n:ℕ=>exists_nat_gt (Real.log (r n)))
  let ix (n:ℕ) := max m (max (ℓ n) (Finset.univ.sup j))
  let B (n:ℕ) := (⋃i,T i (ix n))ᶜ
  have Bc (n:ℕ) : IsCompact (B n) := hm (ix n) (le_max_left _ _)
  have off (n:ℕ) (q:Y) (hq:q∉B n) :
      (χ n=ᶠ[𝓝 q](fun _=>(0:ℝ))) ∨ (g=ᶠ[𝓝 q](fun _=>(0:ℝ))) := by
    have qt : q∈⋃ i,T i (ix n) := by
      by_contra h
      exact hq h
    obtain ⟨i,iq⟩ := mem_iUnion.mp qt
    cases i with
    | none =>
      change q∈k.source ∧ Real.exp ((ix n:ℕ):ℝ)<‖k q‖ at iq
      rw [←eK] at iq
      have rr : 0<r n := zero_lt_one.trans (Rone.trans_lt ((le_max_left _ _).trans_lt (rR n)))
      have l : Real.log (r n)<((ix n:ℕ):ℝ) := (hℓ n).trans_le (by
        exact_mod_cast ((le_max_left (ℓ n) (Finset.univ.sup j)).trans (le_max_right m _)))
      have re : r n<Real.exp ((ix n:ℕ):ℝ) := by
        have h := Real.exp_lt_exp.mpr l
        rwa [Real.exp_log rr] at h
      have O : IsOpen {x:Y|x∈e.source ∧ r n<‖e x‖} :=
        e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
      exact Or.inl ((O.eventually_mem ⟨iq.1,re.trans iq.2⟩).mono (fun x hx=>χzero n x hx.1 hx.2.le))
    | some i =>
      change q∈(J i).source ∧ ((ix n:ℕ):ℝ)<((J i) q).1 at iq
      have jm : j i ≤ ix n := (Finset.le_sup (f:=j) (Finset.mem_univ i)).trans
        ((le_max_right (ℓ n) (Finset.univ.sup j)).trans (le_max_right m _))
      have jm' : (j i:ℝ)≤(ix n:ℝ) := by exact_mod_cast jm
      have nc : N q<a := hc i q iq.1 ((hj i).trans (jm'.trans_lt iq.2))
      have O : IsOpen {x:Y|N x<a} := isOpen_lt NC continuous_const
      exact Or.inr ((O.eventually_mem nc).mono (fun x hx=>actual_MP_rise_zero a b _ ab hx.le))
  obtain ⟨full,pay⟩ := rest_mass_the_same_gated_physical_current_pays_its_exact_outer_flux_on_compact_remainders
    W φcompat g gs g0 E0 gpair χ χs χrange χmono χcover B Bc off χread χI f _ χF lim
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  have pos : 0<∫ x,(W.cutoff g gs).divergence x ∂A.volume := by
    apply rest_actual_positive_energy_of_nonzero_continuous_point A.volume _
      (W.cutoff g gs).divContinuous (fun x=>add_nonneg (mul_nonneg (g0 x) (E0 x)) (gpair x)) full
    have p1 : g p=1 := actual_MP_rise_one a b _ ab bp
    refine ⟨p,?_⟩
    change 0<g p*E p+W.pairing g p
    rw [p1,one_mul]
    exact add_pos_of_pos_of_nonneg hpE (gpair p)
  rw [pay] at pos
  by_contra! no
  exact (not_le_of_gt pos) (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤4*Real.pi) no)

#print axioms the_same_original_old_maximal_graph_pays_positive_ADM_mass_and_the_DOC_lapse_gap_from_its_actual_end_traces_without_an_inner_energy_price
end
end EMClassification.Tod3.RestHarmonic
