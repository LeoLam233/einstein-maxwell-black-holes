import integration_tod3.SpinActualMarkedGlobalEnergyCurrent
import integration_tod3.SpinActualFoldedCompactPairLedger

/-! C30R §8 weighted density on the reflected physical double.
One global smooth spinor comes from each weighted annihilator.
Only the two actual paired geometric books and local E_+ chart
fields enter, never a global matter extension across the seam. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold InnerProductSpace ENNReal Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

def ActualSpinEndHeightCover.actualCompactSourceSpinCurrent
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ξ : ∀ x,F.PhysicalFiber x) (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i) :
    ℕ→RestActualSpatialDivergenceField A :=
  fun n=>F.markedSpinEnergyDivergenceField (D.markedRegularizer n)
    (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)
    (fun p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p))
    (D.actual_markedRegularizer_positive n) (Ψ n) smooth
    (fun p y hy=>Matrix.ext (fun i j=>sym p y hy j i))

variable [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]

theorem ActualSpinEndHeightCover.actual_marked_double_Dirac_dense_from_same_folded_compact_books
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (W : Bool→Set M) (Wo : ∀ k,IsOpen (W k)) (Wp : ∀ k,IsPreconnected (W k))
    (cover : closure (W false∪W true)=univ)
    (sum : A.volume.restrict (W false)+A.volume.restrict (W true)=A.volume)
    (ρ : M→M) (MP : MeasurePreserving ρ (A.volume.restrict (W false)) (A.volume.restrict (W true)))
    (even : ∀ n x,x∈W false→D.markedCutoff n (ρ x)=D.markedCutoff n x)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (E : Bool→M→SpaceModel→Tangent)
    (EC : ∀ k p i,ContinuousOn (fun y=>E k p y i) (A.halfWrittenTarget (W k) p))
    (C : ∀ k,ActualMarkedOneSidedRays (A:=A) D (W k) (E k) Y μ)
    (b V : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot d d≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (R : M→ℝ) (Rc : Continuous R) (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|R x|≤R₀)
    (mark : M→SpaceModel→ℝ)
    (mark1 : ∀ p y,y∈(A.chart p).target→mark p y*mark p y=1)
    (markLocal : ∀ p y,y∈(A.chart p).target→mark p=ᶠ[𝓝 y](fun _=>mark p y))
    (frame : ∀ p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p y) (A.metric p y))
    (sym : ∀ p y,y∈(A.chart p).target→∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (books : ∀ (ξ : ∀ x,F.PhysicalFiber x),F.SmoothSection ξ→F.physicalDirac ξ=F.realZero→
      ∀ (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)),
      let J := D.actualCompactSourceSpinCurrent F ξ Ψ inverse smooth sym
      let src := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (D.markedRegularizer n) R ξ
      let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
      let v := fun n=>F.markedPhysicalSpinRegularizer (D.markedRegularizer n) (ψ n)
      ∃ Bk : ActualFoldedCompactPairLedger D (W false) ρ J src,
      ∃ r : Bool→ℕ→M→ℝ,
        (∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (W k))) ∧
        (∀ k n x,x∈W false→
          let y := actualDoubleOrderedObserve ρ k x
          0≤r k n y ∧ r k n y≤150*Bk.folded k n x) ∧
        ∀ k n p y,y∈A.halfWrittenTarget (W k) p→
          r k n ((A.chart p).symm y)=sq3 ((2:ℝ) • actualNativeFrameD (A.metric p)
            (v n ∘ (A.chart p).symm) y-v n ((A.chart p).symm y) • E k p y)) :
    (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤ := by
  let U := B.actualWeightedDiracRange F smooth D.markedWeight
    D.markedWeight_continuous D.markedWeight_positive
  have A0 : Uᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    rw [Submodule.mem_bot]
    obtain ⟨ξ,ξS,ξD,ξEq,ξL,ψO,srcI,srcL,_⟩ :=
      D.actual_marked_weighted_annihilator_supplies_same_compact_test_sequence F B inverse smooth
        b V native endVol R Rc R₀ R₀p Rb g hg mark mark1 markLocal frame sym pos
    let Ψ := fun n=>(ψO n).1
    obtain ⟨Bk,r,rm,rp,rr⟩ := books ξ ξS ξD Ψ
    obtain ⟨ri,_,rl⟩ := Bk.actual_same_compact_sequence_two_order_transport_limits
      (Wo false).measurableSet sum MP even compatible V endVol srcI srcL r rm rp
    have zero := D.actual_double_same_two_half_transport_limits_force_annihilator_zero μ F B W Wo Wp cover
      E EC C ξ ξS Ψ ξL inverse sym pos r ri rl rr
    by_contra nz
    have H : spinWeightedDualRead A.volume D.markedWeight g=ᵐ[A.volume] 0 := by
      rw [zero] at ξEq
      exact ξEq.symm.mono fun x h=>h.trans (B.readHilbert_sectionZero F x)
    have AC : SpinWeightedMeasure A.volume D.markedWeight≪A.volume := withDensity_absolutelyContinuous _ _
    exact actual_spinWeightedDualRead_nonzero A.volume D.markedWeight D.markedWeight_continuous.measurable
      D.markedWeight_positive g nz (AC.ae_le H)
  change U.topologicalClosure=⊤
  rw [←Submodule.orthogonal_orthogonal_eq_closure,A0,Submodule.bot_orthogonal_eq_top]

#print axioms ActualSpinEndHeightCover.actual_marked_double_Dirac_dense_from_same_folded_compact_books
end
end EMClassification.Tod3.SpinEnd