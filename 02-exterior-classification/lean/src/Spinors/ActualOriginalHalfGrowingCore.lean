import integration_tod3.SpinActualOriginalHalfFoldedExhaustion
import integration_tod3.SpinActualGrowingRegularizedSource
import integration_tod3.SpinActualGrowingPhysicalBulkDefectBudget

/-! The growing tests use the original order exactly once.
The same real source integrates to O(ε), after physical end
subtraction; it pays the same amplitude, connection and geometric
defects on the physical half. No compact support of the actual
growing spinor is assumed here. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

structure ActualSingleHalfGrowingLedger (D : ActualSpinEndHeightCover M I)
    (W : Set M) (ρ : M→M) (J : ℕ→RestActualSpatialDivergenceField A) (src : ℕ→M→ℝ) where
  d : ℕ→M→ℝ
  j : ℕ→M→SpaceModel
  tested : ∀ n,ActualPhysicalCompactSwitchStokes (A:=A) (d n) (j n)
  pairing : ∀ n m,Integrable (actualDoubleSwitchedPairing (A:=A) (j n) (D.markedCutoff m)) A.volume
  eachEnd : ∀ n i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
    |actualDoubleCutoffSpinSwitchDifference (j n) (J n) D.height x|≤ε
  folded_nonnegative : ∀ n x,x∈W→
    0≤actualDoubleSwitchedBulk (d n) (J n) (src n) x+
      actualDoubleSwitchedBulk (d n) (J n) (src n) (ρ x)

def ActualSingleHalfGrowingLedger.folded
    {D : ActualSpinEndHeightCover M I} {W : Set M} {ρ : M→M}
    {J : ℕ→RestActualSpatialDivergenceField A} {src : ℕ→M→ℝ}
    (B : ActualSingleHalfGrowingLedger D W ρ J src) (n : ℕ) (x : M) : ℝ :=
  actualDoubleSwitchedBulk (B.d n) (J n) (src n) x+
    actualDoubleSwitchedBulk (B.d n) (J n) (src n) (ρ x)

theorem actual_growing_subprice_vanishes_on_original_measurable_core
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (W U : Set X)
    (Wm : MeasurableSet W) (Um : MeasurableSet U) (sub : U⊆W) (P R : ℕ→X→ℝ) (C : ℝ) (C₀ : 0≤C)
    (Pi : ∀ n,IntegrableOn (P n) W μ) (P₀ : ∀ n x,x∈W→0≤P n x)
    (budget : ℕ→ℝ) (Pb : ∀ n,(∫ x in W,P n x ∂μ)≤budget n)
    (small : Tendsto budget atTop (𝓝 0))
    (Rm : ∀ n,AEStronglyMeasurable (R n) (μ.restrict U))
    (RP : ∀ n x,x∈U→0≤R n x ∧ R n x≤C*P n x) :
    (∀ n,IntegrableOn (R n) U μ) ∧
    (∀ n,(∫ x in U,R n x ∂μ)≤C*budget n) ∧
    Tendsto (fun n=>∫ x in U,R n x ∂μ) atTop (𝓝 0) := by
  have Ri (n : ℕ) : IntegrableOn (R n) U μ :=
    ((Pi n).mono_set sub).const_mul C |>.mono' (Rm n) ((ae_restrict_mem Um).mono (fun x h=>by
      rw [Real.norm_of_nonneg (RP n x h).1]
      exact (RP n x h).2))
  have Rb (n : ℕ) : (∫ x in U,R n x ∂μ)≤C*budget n := by
    have t := integral_mono_ae (Ri n) (((Pi n).mono_set sub).const_mul C)
      ((ae_restrict_mem Um).mono fun x h=>(RP n x h).2)
    rw [integral_const_mul] at t
    have m : (∫ x in U,P n x ∂μ)≤∫ x in W,P n x ∂μ := by
      have h : ∀ᵐ x ∂μ.restrict W,0≤P n x := (ae_restrict_mem Wm).mono (P₀ n)
      exact setIntegral_mono_set (Pi n) h (Filter.Eventually.of_forall sub)
    exact t.trans (mul_le_mul_of_nonneg_left (m.trans (Pb n)) C₀)
  refine ⟨Ri,Rb,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall (fun n=>integral_nonneg_of_ae ((ae_restrict_mem Um).mono
      fun x h=>(RP n x h).1))) (Eventually.of_forall Rb)⟩
  simpa only [mul_zero] using small.const_mul C

variable [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]

theorem ActualSingleHalfGrowingLedger.actual_growing_same_folded_source_controls_all_core_prices
    {D : ActualSpinEndHeightCover M I} {W W' : Set M} {ρ : M→M}
    {J : ℕ→RestActualSpatialDivergenceField A} {src : ℕ→M→ℝ}
    (B : ActualSingleHalfGrowingLedger D W ρ J src)
    (Wm : MeasurableSet W) (sum : A.volume.restrict W+A.volume.restrict W'=A.volume)
    (MP : MeasurePreserving ρ (A.volume.restrict W) (A.volume.restrict W'))
    (even : ∀ n x,x∈W→D.markedCutoff n (ρ x)=D.markedCutoff n x)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (si : ∀ n,Integrable (src n) A.volume)
    (sl : Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0))
    {L : Type*} (U : L→Set M) (Um : ∀ k,MeasurableSet (U k)) (sub : ∀ k,U k⊆W)
    (r : L→ℕ→M→ℝ) (C : L→ℝ) (C₀ : ∀ k,0≤C k)
    (rm : ∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (U k)))
    (price : ∀ k n x,x∈U k→0≤r k n x ∧ r k n x≤C k*B.folded n x) :
    ∀ k,
      (∀ n,IntegrableOn (r k n) (U k) A.volume) ∧
      (∀ n,(∫ x in U k,r k n x ∂A.volume)≤C k*(∫ x,|src n x| ∂A.volume)) ∧
      Tendsto (fun n=>∫ x in U k,r k n x ∂A.volume) atTop (𝓝 0) := by
  have Q (n : ℕ) :=
    actual_folded_bulk_from_one_original_half_true_exhaustion D (B.d n) (B.j n) (B.tested n)
      (J n) (src n) (si n) compatible (B.pairing n) W W' Wm sum ρ MP even
      (B.folded_nonnegative n) V endVol (B.eachEnd n)
  intro k
  exact actual_growing_subprice_vanishes_on_original_measurable_core A.volume W (U k)
    Wm (Um k) (sub k) B.folded (r k) (C k) (C₀ k) (fun n=>(Q n).1)
    B.folded_nonnegative (fun n=>∫ x,|src n x| ∂A.volume) (fun n=>(Q n).2) sl (rm k) (price k)

#print axioms actual_growing_subprice_vanishes_on_original_measurable_core
#print axioms ActualSingleHalfGrowingLedger.actual_growing_same_folded_source_controls_all_core_prices
end
end EMClassification.Tod3.SpinEnd
