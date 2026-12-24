import integration_tod3.PairedFluxActualTestedSwitchIntegrable

/-! Read a compactly supported weak switch test in an actual
chart, with a measurable unweighted representative and the exact
integrable density. Only data on the true open chart are used. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

def actual_native_switch_cutoff_read (h : SpatialCov2) (a b χ : SpaceModel→ℝ)
    (E J : SpaceModel→Tangent) (x : SpaceModel) : ℝ :=
  χ x*actualNativeSwitchIntrinsicDensity h a b E J x+
    dot (normCutSpatialPartial χ x) (actualNativeSwitchVector a b E J x)

theorem actual_native_switch_cutoff_read_off_support
    (h : SpatialCov2) (a b χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (x : SpaceModel) (off : x∉tsupport χ) :
    actual_native_switch_cutoff_read h a b χ E J x=0 := by
  have e : χ=ᶠ[𝓝 x](fun _=>0) := ((isClosed_tsupport χ).isOpen_compl.eventually_mem off).mono
    (fun _ hx=>image_eq_zero_of_notMem_tsupport hx)
  have d (i : Ix3) : normCutSpatialPartial χ x i=0 := by
    unfold normCutSpatialPartial
    rw [e.fderiv_eq,(hasFDerivAt_const (0:ℝ) x).fderiv]
    rfl
  simp [actual_native_switch_cutoff_read,e.self_of_nhds,d,dot]

theorem actual_native_switch_cutoff_local_measurable_integrable
    (U : Set SpaceModel) (O : IsOpen U) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) U)
    (sy : ∀ y∈U,∀ i j,h y i j=h y j i)
    (po : ∀ y∈U,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (a b χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (aS : ContDiffOn ℝ ∞ a U) (bS : ContDiffOn ℝ ∞ b U)
    (χS : ContDiff ℝ ∞ χ) (χK : HasCompactSupport χ) (sub : tsupport χ⊆U)
    (ES : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) U) (JS : ∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) U) :
    Measurable (actual_native_switch_cutoff_read h a b χ E J) ∧
      Integrable (actual_native_tested_switch_density h a b χ E J) := by
  obtain ⟨p,pd,_,ps,pb,p1⟩ := actual_native_compact_spatial_plateau χK O sub
  let g := actualNativeSpatialExtendMetric p h
  let c := fun y=>p y*a y
  let d := fun y=>p y*b y
  let V := fun y i=>p y*E y i
  let W := fun y i=>p y*J y i
  obtain ⟨Hg,sg,pg⟩ := actual_native_cutoff_metric_extension O p h pd ps pb H sy po
  have gp (y : SpaceModel) : 0<(g y).det := by
    obtain ⟨H,p⟩ := actual_spin_coframe_gram_positive (g y) (sg y) (pg y)
    rw [←H,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos p p
  have S := actual_native_tested_switch_density_integrable_global g Hg sg gp c d χ V W
    (actual_native_cutoff_local_smooth_product O p a pd ps aS)
    (actual_native_cutoff_local_smooth_product O p b pd ps bS) χS χK
    (fun i=>actual_native_cutoff_local_smooth_product O p (fun y=>E y i) pd ps (ES i))
    (fun i=>actual_native_cutoff_local_smooth_product O p (fun y=>J y i) pd ps (JS i))
  let ρ := actualHorizontalChartDensity g
  have ρC : Continuous ρ :=
    (contDiffOn_univ.mp ((actualMatrix_det_contDiffOn univ g (fun i j=>(Hg i j).contDiffOn)).sqrt
      (fun y _=>(gp y).ne'))).continuous
  have gr : Measurable (actual_native_switch_cutoff_read g c d χ V W) := by
    have Z := S.1.div ρC.measurable
    have Q : (fun y=>actual_native_tested_switch_density g c d χ V W y/ρ y)=
        actual_native_switch_cutoff_read g c d χ V W := by
      funext y
      change ρ y*actual_native_switch_cutoff_read g c d χ V W y/ρ y=_
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (gp y)).ne'
    exact Q ▸ Z
  have eq (y : SpaceModel) : actual_native_switch_cutoff_read g c d χ V W y=
      actual_native_switch_cutoff_read h a b χ E J y ∧
      actual_native_tested_switch_density g c d χ V W y=
        actual_native_tested_switch_density h a b χ E J y := by
    by_cases yy : y∈tsupport χ
    · have P := p1.filter_mono (nhds_le_nhdsSet yy)
      have gm : g=ᶠ[𝓝 y]h :=
        (actual_native_cutoff_metric_extension_germ p h p1).filter_mono (nhds_le_nhdsSet yy)
      have ac : c=ᶠ[𝓝 y]a := P.mono (fun y z=>by change p y=1 at z; simp [c,z])
      have bd : d=ᶠ[𝓝 y]b := P.mono (fun y z=>by change p y=1 at z; simp [d,z])
      have EV : V=ᶠ[𝓝 y]E := P.mono (fun y z=>by
        change p y=1 at z
        funext i
        simp [V,z])
      have JW : W=ᶠ[𝓝 y]J := P.mono (fun y z=>by
        change p y=1 at z
        funext i
        simp [W,z])
      have state := actual_native_switched_same_chart_germ h g a b c d E J V W y gm ac bd EV JW
      have vector : actualNativeSwitchVector c d V W y=actualNativeSwitchVector a b E J y := by
        unfold actualNativeSwitchVector
        rw [ac.self_of_nhds,bd.self_of_nhds,EV.self_of_nhds,JW.self_of_nhds]
      have first : actual_native_switch_cutoff_read g c d χ V W y=
          actual_native_switch_cutoff_read h a b χ E J y := by
        unfold actual_native_switch_cutoff_read
        rw [state,vector]
      refine ⟨first,?_⟩
      change actualHorizontalChartDensity g y*actual_native_switch_cutoff_read g c d χ V W y=
        actualHorizontalChartDensity h y*actual_native_switch_cutoff_read h a b χ E J y
      unfold actualHorizontalChartDensity
      rw [first,gm.self_of_nhds]
    · exact ⟨(actual_native_switch_cutoff_read_off_support _ _ _ _ _ _ y yy).trans
        (actual_native_switch_cutoff_read_off_support _ _ _ _ _ _ y yy).symm,
        (actual_native_tested_switch_density_off_support _ _ _ _ _ _ y yy).trans
        (actual_native_tested_switch_density_off_support _ _ _ _ _ _ y yy).symm⟩
  exact ⟨(funext (fun y=>(eq y).1)) ▸ gr,S.2.congr (ae_of_all _ (fun y=>(eq y).2))⟩

#print axioms actual_native_switch_cutoff_local_measurable_integrable
end
end EMClassification.Tod3.SwitchedFlux
