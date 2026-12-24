import integration_tod3.PairedFluxActualOneChartSwitchStokes
import integration_tod3.PairedFluxActualGlobalDoubleLocalBook
import integration_tod3.SpinActualHeightCurrentRead

namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

/-- A *pointwise raw* reader on an open patch strictly inside the original.
No compact test, integral, Stokes law, extension or field on the second copy occurs here. -/
structure ActualOriginalInteriorSwitchWindow (A:ActualSpatialMetricAtlas M) (d:M→ℝ) (j:M→SpaceModel) (p:M) where
  patch : Set M
  center : p∈patch
  openPatch : IsOpen patch
  source : patch⊆(A.chart p).source
  window : Set SpaceModel
  openWindow : IsOpen window
  target : window⊆(A.chart p).target
  image : ∀x∈patch,A.chart p x∈window
  a : SpaceModel→ℝ
  b : SpaceModel→ℝ
  E : SpaceModel→Tangent
  J : SpaceModel→Tangent
  asmooth : ContDiffOn ℝ ∞ a window
  bsmooth : ContDiffOn ℝ ∞ b window
  esmooth : ∀i,ContDiffOn ℝ ∞ (fun y=>E y i) window
  jsmooth : ∀i,ContDiffOn ℝ ∞ (fun y=>J y i) window
  sym : ∀y∈window,∀i k,A.metric p y i k=A.metric p y k i
  pos : ∀y∈window,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w
  divergence : ∀x∈patch,d x=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x)
  current : ∀x∈patch,∀i,((fderiv ℝ (A.transition x p) (A.chart x x)) (j x)) i=actualNativeSwitchVector a b E J (A.chart p x) i

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
theorem ActualOriginalInteriorSwitchWindow.real_original_only_interior_test
    {d:M→ℝ} {j:M→SpaceModel} {p:M} (W:ActualOriginalInteriorSwitchWindow A d j p)
    (c:M→ℝ) (cs:restActualSpatialWrittenSmooth A c) (cK:HasCompactSupport c) (hc:tsupport c⊆W.patch):
    Measurable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) ∧ Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧
    (∫x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0:=by
  classical
  let e:=A.chart p
  let u:=e.target.indicator (c ∘ e.symm)
  let R:=actual_native_switch_cutoff_read (A.metric p) W.a W.b u W.E W.J
  let G:=actual_native_tested_switch_density (A.metric p) W.a W.b u W.E W.J
  let ρ:=actualHorizontalChartDensity (A.metric p)
  let D:=actualPiecewiseSwitchedWeightedAt (A:=A) d j c
  have hsource:tsupport c⊆e.source:=hc.trans W.source
  obtain ⟨uS,uK,uT,uEq⟩:=actual_one_chart_compact_scalar_cutoff_extension p c cs cK hsource
  have Kc:IsCompact (e '' tsupport c):=cK.image_of_continuousOn (e.continuousOn.mono hsource)
  have ub:tsupport u⊆e '' tsupport c:=by
    apply closure_minimal _ Kc.isClosed
    intro y ny
    have ne:u y≠0:=ny
    by_cases ht:y∈e.target
    · have nn:c (e.symm y)≠0:=by rwa [show u y=c (e.symm y) from indicator_of_mem ht _] at ne
      exact ⟨e.symm y,subset_closure nn,e.right_inv ht⟩
    · exact False.elim (ne (indicator_of_notMem ht _))
  have uw:tsupport u⊆W.window:=fun y h=>by rcases ub h with ⟨x,hx,rfl⟩;exact W.image x (hc hx)
  have mt (i k:Ix3):ContDiffOn ℝ ∞ (fun y=>A.metric p y i k) W.window:=(A.metricSmooth p i k).mono W.target
  obtain ⟨RM,GI⟩:=actual_native_switch_cutoff_local_measurable_integrable W.window W.openWindow (A.metric p) mt W.sym W.pos W.a W.b u W.E W.J W.asmooth W.bsmooth uS uK uw W.esmooth W.jsmooth
  have G0:(∫y,G y)=0:=actual_native_switched_compact_test_no_artificial_boundary W.window W.openWindow (A.metric p) mt W.sym W.pos W.a W.b u W.E W.J W.asmooth W.bsmooth uS uK uw W.esmooth W.jsmooth
  have eS:MeasurableSet e.source:=e.open_source.measurableSet
  have eT:MeasurableSet e.target:=e.open_target.measurableSet
  let g:=nullAreaChartExtension e.symm (0:SpaceModel)
  have gm:Measurable g:=nullAreaChartExtension_measurable e.symm 0
  have read (x:M) (hx:x∈e.source):D x=R (e x):=by
    by_cases xc:x∈tsupport c
    · have hW:=hc xc
      let u₀:=A.chart x
      let y:=u₀ x
      let v:=e x
      let T:=A.transition x p
      let V:SpaceModel:=(fderiv ℝ T y) (j x)
      have xx:=A.memSource x
      have xx':x∈u₀.source∩e.source:=⟨xx,hx⟩
      have rv:T y=v:=A.transition_reads xx
      have yt:v∈e.target:=e.map_source hx
      have fd:DifferentiableAt ℝ (c ∘ e.symm) (T y):=by rw [rv];exact (((cs p) v yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
      have germ:((c ∘ e.symm) ∘ T)=ᶠ[𝓝 y] (c ∘ u₀.symm):=(actual_spatialAtlas_local_written_overlap A x p x xx').mono (fun z hz=>by
        change c (e.symm (e (u₀.symm z)))=c (u₀.symm z)
        rw [e.left_inv hz.2.2])
      have paired:(fderiv ℝ (c ∘ u₀.symm) y) (j x)=(fderiv ℝ u v) V:=by
        rw [←germ.fderiv_eq,fderiv_comp _ fd (A.transitionDiff x p x xx'),ContinuousLinearMap.comp_apply,rv,(uEq v yt).fderiv_eq]
      have av:(fderiv ℝ u v) V=dot (normCutSpatialPartial u v) (actualNativeSwitchVector W.a W.b W.E W.J v):=by
        rw [actual_native_spin_dot_as_sum]
        nth_rw 1 [←sum_smul_endUnitAxis V]
        simp only [map_sum,map_smul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show V i=actualNativeSwitchVector W.a W.b W.E W.J v i from W.current x hW i]
        exact mul_comm _ _
      change c x*d x+(fderiv ℝ (c ∘ u₀.symm) y) (j x)=u v*actualNativeSwitchIntrinsicDensity (A.metric p) W.a W.b W.E W.J v+_
      have c0:u v=c x:=
        calc
          u v=c (e.symm v):=Set.indicator_of_mem yt _
          _=c x:=congrArg c (e.left_inv hx)
      rw [c0,W.divergence x hW,paired,av]
    · have off:e x∉tsupport u:=fun hy=>by
        rcases ub hy with ⟨x',h',eq⟩
        exact xc ((e.injOn (hsource h') hx eq) ▸ h')
      exact (actual_piecewise_physical_cutoff_current_zero_off_support d j c xc).trans (actual_native_switch_cutoff_read_off_support _ _ _ _ _ _ _ off).symm
  have DE : D=e.source.indicator (R ∘ g) := by
    funext x
    by_cases hx : x∈e.source
    · rw [indicator_of_mem hx]
      change D x=R (nullAreaChartExtension e.symm (0:SpaceModel) x)
      rw [actual_native_forwardChartExtension_reads_source e hx]
      exact read x hx
    · rw [indicator_of_notMem hx]
      exact actual_piecewise_physical_cutoff_current_zero_off_support d j c (fun H=>hx (hsource H))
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
#print axioms ActualOriginalInteriorSwitchWindow.real_original_only_interior_test
end
end EMClassification.Tod3.SwitchedFlux