import integration_tod3.SpinActualUnreflectedGrowingZeroTail
import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.SpinActualMarkedGrowingSourceBorel
import integration_tod3.PairedFluxActualOriginalSwitchBorel
import integration_tod3.SpinActualOriginalHalfCertifiesAmbientCore

/-! The actual one-sided growing test's source controls one
globally fixed nonnegative bulk. Its tail balance is the scalar
and spin current subtraction on each *same* actual end. It
retains both the gradient and geometric costs for all cores. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization
  RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_unreflected_growing_one_source_produces_true_book_budget
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (t R : M→ℝ) (Rc : Continuous R) (E Z : RestActualSpatialDivergenceField A)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)]
      (fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y)))
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (τ : ℕ→M→ℝ) (τS : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n))
    (τC : ∀ n,Continuous (τ n)) (τ₀ : ∀ n x,0<τ n x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (Ψ : ∀ n,F.SmoothSection (ψ n)) :
    let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let src := fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
    let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n) sm sym
    let K := actualZeroSpatialDivergenceField A
    let W := fun n=>actualPairedWrittenPhysicalSwitch (v n) (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n)).1
      (fun _=>contDiffOn_const) ts E Z sym tr
    let P := fun n=>actualPhysicalPairedBulk (W n) (J n) K (src n)
    let r := fun n=>actualPhysicalTransportSquare (v n) E Z
    (∀ n,Integrable (src n) A.volume) →
    Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) →
    (∀ n i,Tendsto (fun x=>actualPhysicalPairedCutoffBoundary (W n) (J n) K D.height x)
      (D.markedEndFilter i) (𝓝 0)) →
    (∀ n,Measurable (P n) ∧ Integrable (P n) A.volume) ∧
    (∀ n x,0≤r n x ∧ r n x≤P n x ∧ (v n x)^2*defectQuadratic (G.S x)≤defectWeight (G.S x) 1*P n x) ∧
    (∀ n,(∫ x,P n x ∂A.volume)≤∫ x,|src n x| ∂A.volume) ∧
    Tendsto (fun n=>∫ x,P n x ∂A.volume) atTop (𝓝 0) := by
  intro v src J K W P r si sl e
  have price (n : ℕ) (x : M) :
      0≤r n x ∧ r n x≤P n x ∧ (v n x)^2*defectQuadratic (G.S x)≤defectWeight (G.S x) 1*P n x :=
    G.actual_own_pointwise_book_controls_exact_EPlus F (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n) ts sym pos tr sm mark x
  have P0 (n : ℕ) (x : M) : 0≤P n x := (price n x).1.trans (price n x).2.1
  have bounds (n : ℕ) : Integrable (P n) A.volume ∧ (∫ x,P n x ∂A.volume)≤∫ x,|src n x| ∂A.volume := by
    have each (i : I) := D.same_marked_end_limit_uniform i
      (fun x=>actualPhysicalPairedCutoffBoundary (W n) (J n) K D.height x) (e n i)
    have ends := actual_paired_boundary_from_real_endwise_cancellations D (W n) (J n) K compatible V endVol each
    exact actual_marked_physical_nonnegative_spin_bulk_after_exhaustion D (W n) (J n) K (src n)
      (si n) compatible pos (P0 n) ends
  have m (n : ℕ) : Measurable (P n) := by
    have srcM := (ActualC30RMarkedSpinLift.actual_growing_source_is_same_continuous_physical_scalar F (τ n) R (ψ n) (Ψ n) sm Rc
      (τC n) (τS n) (τ₀ n)).measurable
    exact (srcM.add ((J n).divContinuous.measurable.add K.divContinuous.measurable)).sub
      (W n).actual_readIntrinsic_is_same_physical_Borel
  exact ⟨fun n=>⟨m n,(bounds n).1⟩,price,fun n=>(bounds n).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sl
      (Eventually.of_forall fun n=>integral_nonneg (P0 n)) (Eventually.of_forall fun n=>(bounds n).2)⟩

#print axioms ActualSpinEndHeightCover.actual_unreflected_growing_one_source_produces_true_book_budget
end
end EMClassification.Tod3.SpinEnd