import integration_tod3.SpinActualMarkedWeightedDirac
import integration_tod3.SpinActualMarkedDiracLinear

/-! Read the global ordinary annihilator of the true weighted
Dirac image in any actual native box. Every genuine compact
test in that box is allowed. No local annihilator assumption
is added, and the test and volume are never redefined. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9800000

namespace ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_chartDirac_function_germ (F : ActualC30RMarkedSpinLift A)
    (p : M) {u v : SpaceModel→Spin} {x : SpaceModel} (same : u=ᶠ[𝓝 x] v) :
    F.chartDirac p u x=F.chartDirac p v x := by
  have D (i : Ix3) : actualNativeSpinPartial i u x=actualNativeSpinPartial i v x := by
    funext a
    have E : (fun y=>u y a)=ᶠ[𝓝 x](fun y=>v y a) := same.mono (fun _ h=>congrFun h a)
    exact congrArg (fun L : SpaceModel→L[ℝ]ℂ=>L (endUnitAxis i)) E.fderiv_eq
  simp only [chartDirac,frameSpinCov,D,same.self_of_nhds]

theorem actual_marked_chartDirac_off_written_support (F : ActualC30RMarkedSpinLift A)
    (p : M) (u : SpaceModel→Spin) {y : SpaceModel} (hy : y∉tsupport u) :
    F.chartDirac p u y=0 := by
  have E : u=ᶠ[𝓝 y](fun _=>0) := (isClosed_tsupport u).isOpen_compl.eventually_mem hy |>.mono
    (fun _ h=>not_ne_iff.mp (fun hn=>h (subset_closure hn)))
  rw [F.actual_marked_chartDirac_function_germ p E]
  have D (i : Ix3) : actualNativeSpinPartial i (fun _=>0) y=0 := by
    funext a
    unfold actualNativeSpinPartial
    change fderiv ℝ (fun _ : SpaceModel=>(0:ℂ)) y (endUnitAxis i)=0
    rw [(hasFDerivAt_const (0:ℂ) y).fderiv]
    rfl
  simp [chartDirac,frameSpinCov,D,writtenSpinConnection,clV,cl]

theorem inserted_test_actual_section_support (F : ActualC30RMarkedSpinLift A) [T2Space M]
    (p : M) (u : SpaceModel→Spin) (hc : IsCompact (tsupport u)) (hu : tsupport u⊆(A.chart p).target) :
    F.sectionSupport (F.testInsertedFromRealChart p u)⊆(A.chart p).symm '' tsupport u := by
  let e := A.chart p
  have K : IsCompact (e.symm '' tsupport u) := hc.image_of_continuousOn (e.symm.continuousOn.mono hu)
  apply closure_minimal _ K.isClosed
  intro x h
  by_contra N
  by_cases hx : x∈e.source
  · have E : u (e x)=0 := not_ne_iff.mp (fun hn=>N ⟨e x,subset_closure hn,e.left_inv hx⟩)
    have eq : F.testInsertedFromRealChart p u x=F.realZero x := by
      unfold testInsertedFromRealChart
      rw [dite_eq_left hx,E]
      let c : WrittenChart A x := ⟨p,hx⟩
      apply (F.chartEquiv c).injective
      change F.read c (F.write c 0)=F.read c (F.realZero x)
      rw [F.read_write_in_own_chart,F.read_realZero]
    exact h eq
  · apply h
    unfold testInsertedFromRealChart
    rw [dite_eq_right hx]

theorem inserted_test_physical_Dirac_written_same_chart
    (F : ActualC30RMarkedSpinLift A) [T2Space M] (p : M) (u : SpaceModel→Spin)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (Hu : ∀ a,ContDiffOn ℝ ∞ (fun y=>u y a) (A.chart p).target)
    (hc : IsCompact (tsupport u)) (hu : tsupport u⊆(A.chart p).target) :
    EqOn (F.writtenSection (F.physicalDirac (F.testInsertedFromRealChart p u)) p)
      (F.chartDirac p u) (A.chart p).target := by
  let s := F.testInsertedFromRealChart p u
  have H : F.SmoothSection s :=
    F.actual_arbitrary_compact_chart_test_extends_as_smooth_physical_spinor p u smooth Hu hc hu
  intro y hy
  have E := F.physicalDirac_writtenSection_is_actual_written_operator s smooth (F.smooth_is_C1 H) p hy
  have Eq : F.writtenSection s p=ᶠ[𝓝 y] u :=
    ((A.chart p).open_target.eventually_mem hy).mono (F.inserted_test_reads_in_original_chart p u)
  exact E.trans (F.actual_marked_chartDirac_function_germ p Eq)

#print axioms inserted_test_actual_section_support
#print axioms inserted_test_physical_Dirac_written_same_chart
end ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_global_Dirac_annihilator_reads_native_distribution
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (v : M→ActualSpinHilbert) (vm : Measurable v)
    (ann : ∀ s : ∀ x,F.PhysicalFiber x,F.SmoothSection s→IsCompact (F.sectionSupport s)→
      (∫ x,inner ℝ (v x) (B.readHilbert F (F.physicalDirac s) x) ∂A.volume)=0)
    (p : M) (u : SpaceModel→Spin)
    (Hu : ∀ a,ContDiffOn ℝ ∞ (fun y=>u y a) (A.chart p).target)
    (hc : IsCompact (tsupport u)) (hu : tsupport u⊆(A.chart p).target) :
    (∫ y,actualHorizontalChartDensity (A.metric p) y*
      hRe (F.writtenSection (B.writeHilbert F v) p y) (F.chartDirac p u y))=0 := by
  let s := F.testInsertedFromRealChart p u
  let e := A.chart p
  let t := F.physicalDirac s
  let w := B.writeHilbert F v
  let V := fun x=>inner ℝ (v x) (B.readHilbert F t x)
  let R := fun y=>actualHorizontalChartDensity (A.metric p) y*
      hRe (F.writtenSection w p y) (F.chartDirac p u y)
  have H : F.SmoothSection s :=
    F.actual_arbitrary_compact_chart_test_extends_as_smooth_physical_spinor p u smooth Hu hc hu
  have tH : F.SmoothSection t := F.physicalDirac_preserves_actual_smoothness H smooth
  have Vmeas : Measurable V :=
    (show Continuous (fun a : ActualSpinHilbert×ActualSpinHilbert=>inner ℝ a.1 a.2) from
      continuous_inner).measurable.comp
      (vm.prodMk (B.readHilbert_measurable_of_written_continuous F t (fun p a=>(tH p a).continuousOn)))
  have K : IsCompact (e.symm '' tsupport u) := hc.image_of_continuousOn (e.symm.continuousOn.mono hu)
  have sub := F.inserted_test_actual_section_support p u hc hu
  have K₀ : IsCompact (F.sectionSupport s) := K.of_isClosed_subset isClosed_closure sub
  have S₀ : F.sectionSupport t⊆e.source := by
    refine (F.physicalDirac_does_not_expand_support s).trans (sub.trans ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hu hz)
  have V₀ (x : M) (hx : x∉e.source) : V x=0 := by
    have Z : t x=F.realZero x := not_ne_iff.mp (fun E=>hx (S₀ (subset_closure E)))
    unfold V readHilbert
    rw [Z,F.read_realZero]
    change inner ℝ (v x) (0:ActualSpinHilbert)=0
    exact inner_zero_right _
  have R₀ (y : SpaceModel) (hy : y∉e.target) : R y=0 := by
    unfold R
    rw [F.actual_marked_chartDirac_off_written_support p u (fun e=>hy (hu e))]
    simp [hRe]
  have setV : (∫ x in e.source,V x ∂A.volume)=(∫ x,V x ∂A.volume) := by
    rw [←integral_indicator e.open_source.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ (fun x=>?_ )
    by_cases h : x∈e.source
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,V₀ x h]
  have setR : (∫ y,R y)=(∫ y in e.target,R y) := by
    rw [←integral_indicator e.open_target.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ (fun x=>?_ )
    by_cases h : x∈e.target
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,R₀ x h]
  have D := F.inserted_test_physical_Dirac_written_same_chart p u smooth Hu hc hu
  have same (y : SpaceModel) (hy : y∈e.target) :
      R y=actualHorizontalChartDensity (A.metric p) y*V (e.symm y) := by
    let x := e.symm y
    let k : ActualC30RMarkedSpinLift.WrittenChart A x := ⟨p,e.map_target hy⟩
    have read (q : ∀ x,F.PhysicalFiber x) : F.writtenSection q p y=F.read k (q x) := by
      unfold ActualC30RMarkedSpinLift.writtenSection
      rw [dite_eq_left hy]
    have ET : F.read k (t x)=F.chartDirac p u y := (read t).symm.trans (D hy)
    have E := B.chosen_hilbert_inner_same_arbitrary_physical_frame F w t k
    rw [show B.readHilbert F w x=v x from congrFun (B.chosen_read_write_inverse F v) x,ET,←read w] at E
    change R y=actualHorizontalChartDensity (A.metric p) y*inner ℝ (v x) (B.readHilbert F t x)
    unfold R
    rw [E]
  change (∫ y,R y)=0
  rw [setR]
  calc
    _=∫ y in e.target,actualHorizontalChartDensity (A.metric p) y*V (e.symm y) :=
      setIntegral_congr_fun e.open_target.measurableSet same
    _=∫ x in e.source,V x ∂A.volume := by
      rw [A.volume_chart_integral p e.open_source.measurableSet Subset.rfl V Vmeas,e.image_source_eq_target]
    _=0 := setV.trans (ann s H K₀)

#print axioms actual_global_Dirac_annihilator_reads_native_distribution
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford