import integration_tod3.SpinActualMarkedAnnihilatorCompactPreparation
import integration_tod3.SpinActualMarkedCompactErasesSameSpinor
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! C30R's compact-test density using the one original weighted
Hilbert space and exact compact ψ=χ²ξ tests. The physical transport
and annular budgets are the only analytic inputs at this interface.
The annihilator is erased in its original fibre, hence in L². -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators NNReal Manifold InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] [PreconnectedSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_marked_compact_Dirac_dense_from_same_geometric_budgets
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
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
    (mark : M→SpaceModel→ℝ)
    (mark1 : ∀ p y,y∈(A.chart p).target→mark p y*mark p y=1)
    (markLocal : ∀ p y,y∈(A.chart p).target→mark p=ᶠ[𝓝 y](fun _=>mark p y))
    (frame : ∀ p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p y) (A.metric p y))
    (sym : ∀ p y,y∈(A.chart p).target→∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (E Z : RestActualSpatialDivergenceField A)
    (U : Set M) (Uo : IsOpen U) (Une : U.Nonempty) (Ufin : A.volume U≠⊤)
    (price : ∀ (ξ : ∀ x,F.PhysicalFiber x),F.SmoothSection ξ→F.physicalDirac ξ=F.realZero→
      let χ := D.markedCutoff
      let τ := D.markedRegularizer
      let ψ := fun n=>F.actualSquaredCutoffTest (χ n) ξ
      let src := fun n=>ActualC30RFullCutoff.source F (χ n) (τ n) R ξ
      let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
      let r := fun n=>actualPhysicalTransportSquare (v n) E Z
      (∀ n,F.SmoothSection (ψ n) ∧ IsCompact (F.sectionSupport (ψ n))) →
      (∀ n,Integrable (src n) A.volume) →
      Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) →
      (∀ n,Integrable (r n) A.volume) ∧
      Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0) ∧
      (∀ n,IntegrableOn (fun x=>(v n x)^2) U A.volume) ∧
      Tendsto (fun n=>∫ x in U,(v n x)^2 ∂A.volume) atTop (𝓝 0)) :
    (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤ := by
  let W := B.actualWeightedDiracRange F smooth D.markedWeight
    D.markedWeight_continuous D.markedWeight_positive
  have A0 : Wᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    rw [Submodule.mem_bot]
    obtain ⟨ξ,ξS,ξD,ξEq,_,ψO,srcI,srcL,_⟩ :=
      D.actual_marked_weighted_annihilator_supplies_same_compact_test_sequence F B inverse smooth
        b C native endVol R Rc R₀ R₀p Rb g hg mark mark1 markLocal frame sym pos
    obtain ⟨rI,rL,vI,vL⟩ := price ξ ξS ξD
      (fun n=>⟨(ψO n).1,(ψO n).2.1⟩) srcI srcL
    have zero := D.actual_same_compact_budgets_force_original_spinor_zero F ξ ξS (fun n=>(ψO n).1)
      inverse E Z sym pos U Uo Une Ufin rI rL vI vL
    by_contra nz
    have H : spinWeightedDualRead A.volume D.markedWeight g=ᵐ[A.volume] 0 := by
      rw [zero] at ξEq
      exact ξEq.symm.mono fun x h=>h.trans (B.readHilbert_sectionZero F x)
    have AC : SpinWeightedMeasure A.volume D.markedWeight≪A.volume := withDensity_absolutelyContinuous _ _
    exact actual_spinWeightedDualRead_nonzero A.volume D.markedWeight D.markedWeight_continuous.measurable
      D.markedWeight_positive g nz (AC.ae_le H)
  change W.topologicalClosure=⊤
  rw [←Submodule.orthogonal_orthogonal_eq_closure,A0,Submodule.bot_orthogonal_eq_top]

#print axioms ActualSpinEndHeightCover.actual_marked_compact_Dirac_dense_from_same_geometric_budgets
end
end EMClassification.Tod3.SpinEnd