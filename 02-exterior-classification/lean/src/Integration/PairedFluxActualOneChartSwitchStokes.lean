import integration_tod3.PairedFluxActualLocalTestedSwitchIntegrable
import integration_tod3.PairedFluxActualPhysicalCutoffCovariance
import integration_tod3.SpinActualWrittenVolumeAETransfer
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! A compact weak switch test in one chosen true chart is
measurable, integrable in the original glued physical volume,
and has zero weighted divergence integral. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_one_chart_compact_scalar_cutoff_extension
    [T2Space M] (p : M) (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c)
    (cK : HasCompactSupport c) (hc : tsupport c⊆(A.chart p).source) :
    let e := A.chart p
    let b := e.target.indicator (c ∘ e.symm)
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b⊆e.target ∧
      ∀ y∈e.target,b=ᶠ[𝓝 y](c ∘ e.symm) := by
  intro e b
  let K := e '' tsupport c
  have Kc : IsCompact K := cK.image_of_continuousOn (e.continuousOn.mono hc)
  have Kt : K⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hc hx)
  have bK : tsupport b⊆K := by
    apply closure_minimal _ Kc.isClosed
    intro y hy
    have yn : b y≠0 := hy
    by_cases ht : y∈e.target
    · have hn : c (e.symm y)≠0 := by
        rwa [show b y=c (e.symm y) from indicator_of_mem ht _] at yn
      exact ⟨e.symm y,subset_closure hn,e.right_inv ht⟩
    · exact False.elim (yn (indicator_of_notMem ht _))
  have gern (y : SpaceModel) (hy : y∈e.target) : b=ᶠ[𝓝 y](c ∘ e.symm) :=
    (e.open_target.eventually_mem hy).mono (fun _ h=>indicator_of_mem h _)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,Kc.of_isClosed_subset (isClosed_tsupport _) bK,bK.trans Kt,gern⟩
  intro y
  by_cases hy : y∈e.target
  · exact (((cs p) y hy).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq (gern y hy)
  · have off : y∉tsupport b := fun q=>hy (Kt (bK q))
    have N : b=ᶠ[𝓝 y](fun _=>0) :=
      ((isClosed_tsupport b).isOpen_compl.eventually_mem off).mono
        (fun _ q=>image_eq_zero_of_notMem_tsupport q)
    exact contDiffAt_const.congr_of_eventuallyEq N

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]

theorem ActualWrittenSwitchedField.actual_single_physical_chart_switch_test_integral_zero
    (W : ActualWrittenSwitchedField A) (p : M) (c : M→ℝ)
    (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c)
    (hc : tsupport c⊆(A.chart p).source)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    Measurable (W.physicalWeightedAt c) ∧ Integrable (W.physicalWeightedAt c) A.volume ∧
      (∫ x,W.physicalWeightedAt c x ∂A.volume)=0 := by
  let e := A.chart p
  let u := e.target.indicator (c ∘ e.symm)
  let R := actual_native_switch_cutoff_read (A.metric p) (W.left p) (W.right p) u (W.E p) (W.J p)
  let G := actual_native_tested_switch_density (A.metric p) (W.left p) (W.right p) u (W.E p) (W.J p)
  let ρ := actualHorizontalChartDensity (A.metric p)
  let D := W.physicalWeightedAt c
  obtain ⟨uS,uK,uT,uEq⟩ := actual_one_chart_compact_scalar_cutoff_extension p c cs cK hc
  have B (y : SpaceModel) (hy : y∈e.target) (i j : Ix3) : A.metric p y i j=A.metric p y j i :=
    congrFun (congrFun (W.symMetric p y hy) j) i
  obtain ⟨RM,GI⟩ := actual_native_switch_cutoff_local_measurable_integrable e.target e.open_target
    (A.metric p) (A.metricSmooth p) B pos (W.left p) (W.right p) u (W.E p) (W.J p)
    (W.smoothLeft p) (W.smoothRight p) uS uK uT (W.smoothE p) (W.smoothJ p)
  have G0 : (∫ y,G y)=0 := actual_native_switched_compact_test_no_artificial_boundary e.target e.open_target
    (A.metric p) (A.metricSmooth p) B pos (W.left p) (W.right p) u (W.E p) (W.J p)
    (W.smoothLeft p) (W.smoothRight p) uS uK uT (W.smoothE p) (W.smoothJ p)
  have eT : MeasurableSet e.target := e.open_target.measurableSet
  have eS : MeasurableSet e.source := e.open_source.measurableSet
  let g := nullAreaChartExtension e.symm (0:SpaceModel)
  have gm : Measurable g := nullAreaChartExtension_measurable e.symm 0
  have fd (y : SpaceModel) (hy : y∈e.target) : DifferentiableAt ℝ (c ∘ e.symm) y :=
    (((cs p) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have read (x : M) (hx : x∈e.source) : D x=R (e x) := by
    have yT := e.map_source hx
    have Q := W.actual_physical_cutoff_read_any_chart c p x hx (fd (e x) yT)
    have c0 : u (e x)=c (e.symm (e x)) := (uEq (e x) yT).self_of_nhds
    have C0 : normCutSpatialPartial u (e x)=normCutSpatialPartial (c ∘ e.symm) (e x) := by
      funext i
      unfold normCutSpatialPartial
      rw [(uEq (e x) yT).fderiv_eq]
    unfold R actual_native_switch_cutoff_read
    unfold ActualWrittenSwitchedField.weightInChart at Q
    dsimp only at Q
    rw [c0,C0]
    exact Q
  have DE : D=e.source.indicator (R ∘ g) := by
    funext x
    by_cases hx : x∈e.source
    · rw [indicator_of_mem hx]
      change D x=R (nullAreaChartExtension e.symm (0:SpaceModel) x)
      rw [actual_native_forwardChartExtension_reads_source e hx]
      exact read x hx
    · rw [indicator_of_notMem hx]
      exact W.actual_physical_cutoff_off_support c x (fun H=>hx (hc H))
  have DM : Measurable D := DE.symm ▸ (RM.comp gm).indicator eS
  let ν := (volume : Measure SpaceModel).restrict e.target
  let density := fun y=>ENNReal.ofReal (ρ y)
  have denM : AEMeasurable density ν :=
    ((A.chartDensity_continuousOn p).aemeasurable eT).ennreal_ofReal
  have denFinite : ∀ᵐ x ∂ν,density x<⊤ := ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  have RI : Integrable R ((A.writtenVolume p).restrict e.target) := by
    change Integrable R (((volume : Measure SpaceModel).withDensity density).restrict e.target)
    rw [restrict_withDensity eT]
    apply (integrable_withDensity_iff_integrable_smul₀' denM denFinite).mpr
    have EQ (y : SpaceModel) : (density y).toReal • R y=G y := by
      unfold density
      rw [ENNReal.toReal_ofReal (show 0≤ρ y from Real.sqrt_nonneg _),smul_eq_mul]
      rfl
    exact (GI.mono_measure Measure.restrict_le_self).congr (ae_of_all _ (fun y=>(EQ y).symm))
  have physImage : A.physicalImage p e.target=e.source := e.symm.image_source_eq_target
  have MP := A.physicalWindow_forward_measurePreserving p eT (Subset.refl _)
  rw [physImage] at MP
  have CI : Integrable (R ∘ g) (A.volume.restrict e.source) := MP.integrable_comp_of_integrable RI
  have DI : Integrable D A.volume := DE.symm ▸ (integrable_indicator_iff eS).mpr CI
  refine ⟨DM,DI,?_⟩
  have Doff (x : M) (hx : x∉e.source) : D x=0 := by rw [DE,indicator_of_notMem hx]
  have Goff (y : SpaceModel) (hy : y∉e.target) : G y=0 :=
    actual_native_tested_switch_density_off_support _ _ _ _ _ _ y (fun H=>hy (uT H))
  calc
    _=(∫ x in e.source,D x ∂A.volume) :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ Doff)).symm
    _=(∫ y in e.target,ρ y*D (e.symm y)) := by
      rw [A.volume_chart_integral p eS (Subset.refl _) D DM]
      change (∫ y in e '' e.source,ρ y*D (e.symm y))=_
      rw [e.image_source_eq_target]
    _=(∫ y in e.target,G y) := by
      apply setIntegral_congr_fun eT
      intro y hy
      change ρ y*D (e.symm y)=G y
      rw [read (e.symm y) (e.map_target hy),e.right_inv hy]
      rfl
    _=(∫ y,G y) := setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ Goff)
    _=0 := G0

#print axioms ActualWrittenSwitchedField.actual_single_physical_chart_switch_test_integral_zero
end
end EMClassification.Tod3.SwitchedFlux
