import integration_tod3.SpinActualGrowingSameSequenceTrace
import integration_tod3.SpinActualGrowingRegularizedSource
import integration_tod3.SpinActualOriginalHalfGrowingCore

/-! The actual compact corrections produced by the dense Dirac
range give, for the same growing spinors, the exact source used
in the original-order folded book. This removes the small-source
premise from the downstream growing argument. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_growing_corrected_sequence_pays_its_own_folded_book_source
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (dense : (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀)
    (seed : MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))
    (R : M→ℝ) (Rc : Continuous R) (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|R x|≤R₀)
    (ΛI : Integrable (D.markedPhysicalRegularizationDensity F) A.volume) :
    let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
    let τ := fun n x=>ε n*(D.markedWeight x:ℝ)
    ∃ η : ℕ→(∀ x,F.PhysicalFiber x),
      let ψ := fun n=>F.sectionAdd ψ₀ (η n)
      let src := fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
      (∀ n,F.SmoothSection (η n) ∧ IsCompact (F.sectionSupport (η n))) ∧
      (∀ n,F.SmoothSection (ψ n)) ∧
      (∀ n i,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x ∧
        F.physicalDirac (ψ n) x=F.physicalDirac ψ₀ x) ∧
      (∀ n,Integrable (src n) A.volume) ∧
      (∀ n,(∫ x,|src n x| ∂A.volume)≤
        ε n*(2+(2+R₀)*(∫ x,D.markedPhysicalRegularizationDensity F x ∂A.volume))) ∧
      Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) := by
  intro ε τ
  obtain ⟨η,sη,L,tails,εlim⟩ := D.actual_growing_same_seed_complete_small_error_sequence
    F B smooth dense ψ₀ S₀ seed
  let ψ := fun n=>F.sectionAdd ψ₀ (η n)
  let src := fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
  have s (n : ℕ) : F.SmoothSection (ψ n) := by
    intro p i
    exact ((S₀ p i).add ((sη n).1 p i)).congr
      (fun _ h=>congrFun (F.writtenSection_add_in_target ψ₀ (η n) p h) i)
  have source (n : ℕ) := D.actual_growing_same_spin_book_source_cost F B inverse smooth
    (ψ n) (s n) R Rc R₀ R₀p Rb ΛI (ε n) (by unfold ε; positivity) (L n).1 (L n).2
  have small : Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall (fun n=>integral_nonneg (fun x=>abs_nonneg (src n x))))
      (Eventually.of_forall (fun n=>(source n).2))
    simpa only [zero_mul] using εlim.mul_const (2+(2+R₀)*(∫ x,D.markedPhysicalRegularizationDensity F x ∂A.volume))
  exact ⟨η,sη,s,tails,fun n=>(source n).1,fun n=>(source n).2,small⟩

#print axioms ActualSpinEndHeightCover.actual_growing_corrected_sequence_pays_its_own_folded_book_source
end
end EMClassification.Tod3.SpinEnd
