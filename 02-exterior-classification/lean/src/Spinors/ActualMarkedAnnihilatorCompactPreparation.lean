import integration_tod3.SpinActualMarkedFullSourceVanishes
import integration_tod3.SpinActualMarkedNormalizedSpinor

/-! The same global Hilbert annihilator supplies all original
compact tests, their vanishing full source, and the pointwise
normalized amplitude limit. This makes no additional Dirac
regularity or compact approximation premise. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinEndHeightCover

theorem actual_marked_weighted_annihilator_supplies_same_compact_test_sequence
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (b C : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot d d≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal C)
    (R : M→ℝ) (Rc : Continuous R) (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|R x|≤R₀)
    (g : SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(D.markedWeight x)⁻¹))
    (ann : g∈(B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive)ᗮ)
    (mark : M→SpaceModel→ℝ)
    (mark1 : ∀ p y,y∈(A.chart p).target→mark p y*mark p y=1)
    (markLocal : ∀ p y,y∈(A.chart p).target→mark p=ᶠ[𝓝 y](fun _=>mark p y))
    (frame : ∀ p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p y) (A.metric p y))
    (sym : ∀ p y,y∈(A.chart p).target→∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ∃ ξ : ∀ x,F.PhysicalFiber x,
      let χ := D.markedCutoff
      let τ := D.markedRegularizer
      let ψ := fun n=>F.actualSquaredCutoffTest (χ n) ξ
      let q := fun n=>F.markedPhysicalNormalizedSpinor (τ n) (ψ n)
      let E := fun n=>ActualC30RFullCutoff.source F (χ n) (τ n) R ξ
      F.SmoothSection ξ ∧ F.physicalDirac ξ=F.realZero ∧
      B.readHilbert F ξ=ᵐ[A.volume] spinWeightedDualRead A.volume D.markedWeight g ∧
      MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight) ∧
      (∀ n,F.SmoothSection (ψ n) ∧ IsCompact (F.sectionSupport (ψ n)) ∧ F.SmoothSection (q n)) ∧
      (∀ n,Integrable (E n) A.volume) ∧
      Tendsto (fun n=>∫ x,|E n x| ∂A.volume) atTop (𝓝 0) ∧
      ∀ x,Tendsto (fun n=>F.squaredNorm (q n x)) atTop (𝓝 (F.markedPhysicalSpinNorm ξ x)) := by
  obtain ⟨ξ,ξS,Z,ae,L⟩ := B.actual_weighted_Dirac_annihilator_is_same_global_smooth_null F smooth
    D.markedWeight D.markedWeight_continuous D.markedWeight_positive g ann
    mark mark1 markLocal frame sym pos
  obtain ⟨Cχ,χinf,_⟩ := D.actual_wide_cutoff_annihilator_source_vanishes F B inverse smooth b C native endVol
    ξ ξS Z L
  obtain ⟨EI,EL⟩ := D.actual_same_compact_sequence_full_spin_source_tends_zero F B inverse smooth b C native endVol
    ξ ξS Z L R Rc R₀ R₀p Rb
  refine ⟨ξ,ξS,Z,ae,L,?_,EI,EL,?_⟩
  · intro n
    obtain ⟨S,K,_⟩ := Cχ n
    have τS : ActualC30RMarkedSpinLift.SmoothRealScalar A (D.markedRegularizer n) :=
      fun p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p)
    exact ⟨S,K,F.actual_marked_normalized_spinor_smooth (D.markedRegularizer n)
      (F.actualSquaredCutoffTest (D.markedCutoff n) ξ) τS (D.actual_markedRegularizer_positive n) S⟩
  · intro x
    apply F.actual_marked_normalized_cutoff_amplitude_tends_to_same_physical_norm
      D.markedCutoff D.markedRegularizer ξ _ D.actual_markedRegularizer_positive x (χinf x)
      (D.actual_markedRegularizer_tends_to_zero x)
    intro n y
    have tp : 0<actualC30RSpinCutoffScale n := by unfold actualC30RSpinCutoffScale; positivity
    obtain ⟨a,k,_,_⟩ := actual_spin_smooth_tail_cutoff_reads (actualC30RSpinCutoffScale n) (D.height y) tp
    exact (abs_of_nonneg a).trans_le k

#print axioms actual_marked_weighted_annihilator_supplies_same_compact_test_sequence
end ActualSpinEndHeightCover
end
end EMClassification.Tod3.SpinEnd
