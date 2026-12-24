import integration_tod3.SpinActualOneSidedWeightedRays
import integration_tod3.SpinActualPhysicalTailGrowingAnnulus

/-! Transport the actual folded scalar-gradient defect to an entire
original logarithmic end. The opposite copy is not used and there
is no assumption that the test spinors have bounded support radii. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualMarkedOneSidedRays.true_radial_square_paid_by_original_open_half
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ)
    (Wm : MeasurableSet W) (G : M→ℝ) (G₀ : ∀ x∈W,0≤G x)
    (GI : IntegrableOn G W A.volume) (r : Y×ℝ→ℝ) (K : ℝ) (K₀ : 0≤K)
    (rM : AEStronglyMeasurable (fun z=>(r z)^2) (μ.prod (volume.restrict (Ici C.s₀))))
    (point : ∀ a t,t∈Ici C.s₀→(r (a,t))^2≤K*G (C.map (a,t))) :
    let ν := μ.prod (volume.restrict (Ioi C.s₀))
    Integrable (fun z=>(r z)^2) ν ∧
      (∫ z,(r z)^2 ∂ν)≤K*(ENNReal.ofReal C.volumeConstant).toReal*(∫ x in W,G x ∂A.volume) := by
  intro ν
  let ν' := μ.prod (volume.restrict (Ici C.s₀))
  let H := W.indicator G
  let ec := ENNReal.ofReal C.volumeConstant
  have eq : ν=ν' := congrArg (Measure.prod μ) (Measure.restrict_congr_set Ioi_ae_eq_Ici)
  have HI : Integrable H A.volume := (integrable_indicator_iff Wm).mpr GI
  have H₀ (x : M) : 0≤H x := by
    by_cases hx : x∈W
    · change 0≤W.indicator G x
      rw [indicator_of_mem hx]
      exact G₀ x hx
    · change 0≤W.indicator G x
      rw [indicator_of_notMem hx]
  have IT : Integrable H (ec • A.volume) := HI.smul_measure ENNReal.ofReal_ne_top
  have IM : Integrable H (Measure.map C.map ν') := IT.mono_measure C.volumeCompare
  have IP : Integrable (H ∘ C.map) ν' :=
    (integrable_map_measure IM.aestronglyMeasurable C.tailMeasured).mp IM
  have tail : ∀ᵐ z ∂ν',z.2∈Ici C.s₀ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.preimage measurable_snd)).2
      (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)
  have pt : ∀ᵐ z ∂ν',(r z)^2≤K*(H ∘ C.map) z := tail.mono fun z hz=>by
    change (r z)^2≤K*W.indicator G (C.map z)
    rw [indicator_of_mem (C.stays z.1 z.2 hz)]
    exact point z.1 z.2 hz
  have IR : Integrable (fun z=>(r z)^2) ν' := (IP.const_mul K).mono' rM
    (pt.mono fun z hz=>by simpa only [Real.norm_of_nonneg (sq_nonneg (r z))] using hz)
  have B : (∫ z,(r z)^2 ∂ν')≤K*(∫ z,(H ∘ C.map) z ∂ν') := by
    rw [←integral_const_mul]
    exact integral_mono_ae IR (IP.const_mul K) pt
  have C' : (∫ z,(H ∘ C.map) z ∂ν')≤ec.toReal*(∫ x in W,G x ∂A.volume) := by
    rw [show (∫ z,(H ∘ C.map) z ∂ν')=∫ x,H x ∂Measure.map C.map ν' from
      (integral_map C.tailMeasured IM.aestronglyMeasurable).symm]
    have Hs := integral_mono_measure C.volumeCompare (ae_of_all _ H₀) IT
    rw [integral_smul_measure,smul_eq_mul] at Hs
    simpa only [H,integral_indicator Wm] using Hs
  rw [eq]
  exact ⟨IR,B.trans ((mul_le_mul_of_nonneg_left C' K₀).trans_eq (by ring))⟩

#print axioms ActualMarkedOneSidedRays.true_radial_square_paid_by_original_open_half
end
end EMClassification.Tod3.SpinEnd
