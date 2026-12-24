import integration_tod3.SpinActualOriginalHalfGrowingCore
import integration_tod3.SpinActualOriginalHalfCertifiesAmbientCore

/-! The full original-half folded book is the very pressure used
on every finite open core. The same exhaustion pays the unchanged
pointwise defects, with no second chosen source or compact support
assumption on the growing correction plus seed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSingleHalfGrowingLedger.actual_same_folded_book_price_paid_on_every_original_core
    {D : ActualSpinEndHeightCover M I} {W W' : Set M} {ρ : M→M}
    {J : ℕ→RestActualSpatialDivergenceField A} {src : ℕ→M→ℝ}
    (B : ActualSingleHalfGrowingLedger D W ρ J src)
    (Wm : MeasurableSet W) (sum : A.volume.restrict W+A.volume.restrict W'=A.volume)
    (MP : MeasurePreserving ρ (A.volume.restrict W) (A.volume.restrict W'))
    (even : ∀ n x,x∈W→D.markedCutoff n (ρ x)=D.markedCutoff n x)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (V : ℝ) (vol : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (si : ∀ n,Integrable (src n) A.volume) (sl : Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0))
    (dm : ∀ n,Measurable (B.d n)) (sm : ∀ n,Measurable (src n)) :
    (∀ n,Measurable (B.folded n)) ∧
    ∀ G : ActualOriginalSideFiniteCore A W,
      (∀ n x,x∈G.core→0≤B.folded n x) ∧
      (∀ n,IntegrableOn (B.folded n) G.core A.volume) ∧
      (∀ n,(∫ x in G.core,B.folded n x ∂A.volume)≤∫ x,|src n x| ∂A.volume) ∧
      Tendsto (fun n=>∫ x in G.core,B.folded n x ∂A.volume) atTop (𝓝 0) := by
  have m (n : ℕ) : Measurable (B.folded n) := by
    have f : Measurable (actualDoubleSwitchedBulk (B.d n) (J n) (src n)) :=
      ((sm n).add (J n).divContinuous.measurable).sub (dm n)
    exact f.add (f.comp MP.measurable)
  refine ⟨m,fun G=>?_⟩
  have sub : G.core⊆W := subset_closure.trans G.staysOriginal
  obtain ⟨Pi,Pb,PL⟩ := B.actual_growing_same_folded_source_controls_all_core_prices
    Wm sum MP even compatible V vol si sl (fun _ : Unit=>G.core)
    (fun _=>G.coreOpen.measurableSet) (fun _=>sub) (fun _=>B.folded) (fun _=>1)
    (fun _=>zero_le_one) (fun _ n=>(m n).aestronglyMeasurable)
    (fun _ n x hx=>⟨B.folded_nonnegative n x (sub hx),by rw [one_mul]⟩) ()
  exact ⟨fun n x hx=>B.folded_nonnegative n x (sub hx),Pi,
    (fun n=>by simpa only [one_mul] using Pb n),PL⟩

#print axioms ActualSingleHalfGrowingLedger.actual_same_folded_book_price_paid_on_every_original_core
end
end EMClassification.Tod3.SpinEnd