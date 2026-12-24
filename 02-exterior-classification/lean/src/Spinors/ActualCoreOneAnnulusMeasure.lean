import integration_tod3.SpinActualOneSidedWeightedRays
import integration_tod3.SpinActualMarkedPolarPhysicalVolume

/-! A real product annulus on the distinguished end is measured
by the exact physical volume of its containing compact core.
This applies to arbitrary integrable amplitudes on that core. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8800000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_same_annulus_product_mass
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] (s : ℝ) :
    (μ.prod (volume.restrict (Ioc s (s+1)))).real univ=μ.real univ := by
  have l : (volume : Measure ℝ) (Ioc s (s+1))=1 := by simp [Real.volume_Ioc]
  unfold Measure.real
  rw [Measure.prod_apply MeasurableSet.univ]
  simp only [preimage_univ,Measure.restrict_apply_univ,l,lintegral_const,one_mul]

theorem ActualMarkedOneSidedRays.true_annulus_integrable_over_one_physical_core
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ)
    (U : Set M) (Um : MeasurableSet U)
    (images : ∀ a t,t∈Ioc C.s₀ (C.s₀+1)→C.map (a,t)∈U)
    (w : M→ℝ) (w₀ : ∀ x∈U,0≤w x) (I : IntegrableOn w U A.volume) :
    let ν := μ.prod (volume.restrict (Ioc C.s₀ (C.s₀+1)))
    Integrable (w ∘ C.map) ν ∧
      (∫ z,(w ∘ C.map) z ∂ν)≤(ENNReal.ofReal C.volumeConstant).toReal*(∫ x in U,w x ∂A.volume) := by
  intro ν
  let ν₀ := μ.prod (volume.restrict (Ici C.s₀))
  let e := ENNReal.ofReal C.volumeConstant
  let w₀' := U.indicator w
  have T : ν≤ν₀ := by
    apply Measure.le_iff.mpr
    intro S SM
    change (μ.prod (volume.restrict (Ioc C.s₀ (C.s₀+1)))) S≤(μ.prod (volume.restrict (Ici C.s₀))) S
    rw [Measure.prod_apply SM,Measure.prod_apply SM]
    apply lintegral_mono
    intro a
    exact (Measure.restrict_mono (fun _ ht=>ht.1.le) le_rfl) _
  have MP := C.tailMeasured.mono_measure T
  have productMap : Measure.map C.map ν≤Measure.map C.map ν₀ := by
    apply Measure.le_iff.mpr
    intro S SM
    rw [Measure.map_apply_of_aemeasurable MP SM,Measure.map_apply_of_aemeasurable C.tailMeasured SM]
    exact T _
  have V : Measure.map C.map ν≤e • A.volume := productMap.trans C.volumeCompare
  have WI : Integrable w₀' A.volume := (integrable_indicator_iff Um).mpr I
  have W₀ (x : M) : 0≤w₀' x := by
    change 0≤U.indicator w x
    by_cases hx : x∈U
    · rw [indicator_of_mem hx]
      exact w₀ x hx
    · rw [indicator_of_notMem hx]
  have WS : Integrable w₀' (e • A.volume) := WI.smul_measure ENNReal.ofReal_ne_top
  have WM := WS.mono_measure V
  have WC := (integrable_map_measure WM.aestronglyMeasurable MP).mp WM
  have inside : ∀ᵐ z ∂ν,z.2∈Ioc C.s₀ (C.s₀+1) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
  have Q : w ∘ C.map=ᵐ[ν]w₀' ∘ C.map := inside.mono fun z hz=>by
    change w (C.map z)=U.indicator w (C.map z)
    rw [indicator_of_mem (images z.1 z.2 hz)]
  refine ⟨WC.congr Q.symm,?_⟩
  rw [integral_congr_ae Q,
    show (∫ z,(w₀' ∘ C.map) z ∂ν)=∫ x,w₀' x ∂Measure.map C.map ν from
      (integral_map MP WM.aestronglyMeasurable).symm]
  have LL := integral_mono_measure V (ae_of_all _ W₀) WS
  rw [integral_smul_measure,smul_eq_mul] at LL
  simpa only [w₀',integral_indicator Um] using LL

#print axioms actual_same_annulus_product_mass
#print axioms ActualMarkedOneSidedRays.true_annulus_integrable_over_one_physical_core
end
end EMClassification.Tod3.SpinEnd
