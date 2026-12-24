import integration_tod3.SpinActualFoldedDoubleExhaustion
import integration_tod3.SpinActualFoldedPriceToHalfTransport
import integration_tod3.SpinActualDoubleSameAnnihilatorZero

/-! Two orders of the actual pair use a single compact spin
sequence, source and spin current. The geometry supplies the
two tested scalar currents, true ends and the pointwise folded
receipt; all integral prices follow by one physical exhaustion. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

def actualDoubleOrderedObserve (ρ : M→M) (k : Bool) : M→M :=
  if k then ρ else id

structure ActualFoldedCompactPairLedger (D : ActualSpinEndHeightCover M I)
    (W : Set M) (ρ : M→M) (J : ℕ→RestActualSpatialDivergenceField A) (src : ℕ→M→ℝ) where
  d : Bool→ℕ→M→ℝ
  j : Bool→ℕ→M→SpaceModel
  tested : ∀ k n,ActualPiecewiseSwitchPhysicalLocalBook (A:=A) (d k n) (j k n)
  pairing : ∀ k n m,Integrable (actualDoubleSwitchedPairing (A:=A) (j k n) (D.markedCutoff m)) A.volume
  eachEnd : ∀ k n i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualDoubleCutoffSpinSwitchDifference (j k n) (J n) D.height x|≤ε
  folded_nonnegative : ∀ k n x,x∈W→
    0≤actualDoubleSwitchedBulk (d k n) (J n) (src n) x+
      actualDoubleSwitchedBulk (d k n) (J n) (src n) (ρ x)

def ActualFoldedCompactPairLedger.folded
    {D : ActualSpinEndHeightCover M I} {W : Set M} {ρ : M→M}
    {J : ℕ→RestActualSpatialDivergenceField A} {src : ℕ→M→ℝ}
    (B : ActualFoldedCompactPairLedger D W ρ J src) (k : Bool) (n : ℕ) (x : M) : ℝ :=
  actualDoubleSwitchedBulk (B.d k n) (J n) (src n) x+
    actualDoubleSwitchedBulk (B.d k n) (J n) (src n) (ρ x)

variable [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]

theorem ActualFoldedCompactPairLedger.actual_same_compact_sequence_two_order_transport_limits
    {D : ActualSpinEndHeightCover M I} {W : Bool→Set M} {ρ : M→M}
    {J : ℕ→RestActualSpatialDivergenceField A} {src : ℕ→M→ℝ}
    (B : ActualFoldedCompactPairLedger D (W false) ρ J src)
    (Wm : MeasurableSet (W false))
    (sum : A.volume.restrict (W false)+A.volume.restrict (W true)=A.volume)
    (MP : MeasurePreserving ρ (A.volume.restrict (W false)) (A.volume.restrict (W true)))
    (even : ∀ n x,x∈W false→D.markedCutoff n (ρ x)=D.markedCutoff n x)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (si : ∀ n,Integrable (src n) A.volume) (sl : Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0))
    (r : Bool→ℕ→M→ℝ) (rm : ∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (W k)))
    (price : ∀ k n x,x∈W false→
      let y := actualDoubleOrderedObserve ρ k x
      0≤r k n y ∧ r k n y≤150*B.folded k n x) :
    (∀ k n,IntegrableOn (r k n) (W k) A.volume) ∧
    (∀ k n,(∫ x in W k,r k n x ∂A.volume)≤150*(∫ x,|src n x| ∂A.volume)) ∧
    (∀ k,Tendsto (fun n=>∫ x in W k,r k n x ∂A.volume) atTop (𝓝 0)) := by
  have P (k : Bool) : MeasurePreserving (actualDoubleOrderedObserve ρ k)
      (A.volume.restrict (W false)) (A.volume.restrict (W k)) := by
    cases k
    · exact MeasurePreserving.id _
    · exact MP
  have pair (k : Bool) (n : ℕ) :
      IntegrableOn (B.folded k n) (W false) A.volume ∧
      (∫ x in W false,B.folded k n x ∂A.volume)≤∫ x,|src n x| ∂A.volume :=
    actual_folded_double_pair_bulk_nonnegative_after_true_exhaustion D (B.d k n) (B.j k n) (B.tested k n)
      (J n) (src n) (si n) compatible (B.pairing k n) (W false) (W true) Wm sum ρ MP even
      (B.folded_nonnegative k n) V endVol (B.eachEnd k n)
  have take (k : Bool) := actual_double_folded_price_goes_back_to_the_selected_physical_half A.volume
    (W false) (W k) Wm (actualDoubleOrderedObserve ρ k) (P k) (B.folded k) (r k)
    (fun n=>∫ x,|src n x| ∂A.volume) (fun n=>(pair k n).1) (fun n=>(pair k n).2)
    (rm k) (price k) sl
  exact ⟨fun k n=>(take k).1 n,fun k n=>(take k).2.1 n,fun k=>(take k).2.2⟩

#print axioms ActualFoldedCompactPairLedger.actual_same_compact_sequence_two_order_transport_limits
end
end EMClassification.Tod3.SpinEnd