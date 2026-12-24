import integration_tod3.SpinActualMarkedCompactDiracDensity
import integration_tod3.SpinActualMarkedWeightedRayRigidity

/-! The weak genuine radial lower bound replaces the compact annulus
estimate: the *same weighted annihilator* would grow on every true
late ray unless its amplitude vanishes identically. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators NNReal Manifold InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] [PreconnectedSpace M] {A : ActualSpatialMetricAtlas M}

omit [T2Space M] [LocallyCompactSpace M] in
theorem ActualSpinEndHeightCover.actual_same_compact_transport_and_weighted_ray_force_original_spinor_zero
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (ψs : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (C : ActualMarkedWeightedOuterRays D E Z Y μ)
    (ξL : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight)) :
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let v := fun n=>F.markedPhysicalSpinRegularizer (D.markedRegularizer n) (ψ n)
    let r := fun n=>actualPhysicalTransportSquare (v n) E Z
    (∀ n,Integrable (r n) A.volume) →
    Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0) →
    ξ=F.realZero := by
  intro ψ v r rI rL
  let X := fun x=>F.squaredNorm (ξ x)
  have Uc : Continuous X := F.physical_squaredNorm_continuous_from_native_tests ξ
    (fun p a=>(ξs p a).continuousOn)
  have US : restActualSpatialWrittenSmooth A X := F.actual_marked_norm_smooth_square ξ ξs
  have E₀ (p : M) (i : Ix3) :
      ContinuousOn (fun y=>actualPhysicalTransportNativeEPlus E Z p y i) (A.chart p).target :=
    actual_physicalTransportNativeEPlus_continuous_on E Z p i (sym p) (pos p)
  have D₀ := D.actual_same_compact_tests_recover_squared_amplitude_equation
    F ξ ξs ψs inverse E Z sym pos rI rL
  obtain ⟨a,ha⟩ := C.actual_original_weighted_spin_norm_zero_on_one_ray μ F B ξ ξs ξL sym pos D₀
  let x := C.map (a,C.s₀)
  have hx : X x=0 := ha
  have Xz := actual_physical_smooth_square_amplitude_zero_propagates A X Uc
    (fun x=>F.actual_marked_squaredNorm_nonnegative (ξ x)) US
    (actualPhysicalTransportNativeEPlus E Z) E₀ sym pos D₀ x hx
  funext y
  let p : ActualC30RMarkedSpinLift.WrittenChart A y := ⟨y,A.memSource y⟩
  have H : sqSpin (F.read p (ξ y))=0 :=
    (F.squaredNorm_same_true_frame p (ξ y)).symm.trans (Xz y)
  have Q := actual_sqSpin_zero_forces_zero H
  calc
    ξ y=F.write p (F.read p (ξ y)) := (F.write_read_in_own_chart p (ξ y)).symm
    _=F.write p (F.read p (F.realZero y)) := by rw [Q,F.read_realZero]
    _=F.realZero y := F.write_read_in_own_chart p (F.realZero y)


theorem ActualSpinEndHeightCover.actual_marked_compact_Dirac_dense_from_same_transport_and_weighted_ray
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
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
    (rays : ActualMarkedWeightedOuterRays D E Z Y μ)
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
      Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0)) :
    (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤ := by
  let W := B.actualWeightedDiracRange F smooth D.markedWeight
    D.markedWeight_continuous D.markedWeight_positive
  have A0 : Wᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    rw [Submodule.mem_bot]
    obtain ⟨ξ,ξS,ξD,ξEq,ξL,ψO,srcI,srcL,_⟩ :=
      D.actual_marked_weighted_annihilator_supplies_same_compact_test_sequence F B inverse smooth
        b C native endVol R Rc R₀ R₀p Rb g hg mark mark1 markLocal frame sym pos
    obtain ⟨rI,rL⟩ := price ξ ξS ξD
      (fun n=>⟨(ψO n).1,(ψO n).2.1⟩) srcI srcL
    have zero := D.actual_same_compact_transport_and_weighted_ray_force_original_spinor_zero μ
      F B ξ ξS (fun n=>(ψO n).1) inverse E Z sym pos rays ξL rI rL
    by_contra nz
    have H : spinWeightedDualRead A.volume D.markedWeight g=ᵐ[A.volume] 0 := by
      rw [zero] at ξEq
      exact ξEq.symm.mono fun x h=>h.trans (B.readHilbert_sectionZero F x)
    have AC : SpinWeightedMeasure A.volume D.markedWeight≪A.volume := withDensity_absolutelyContinuous _ _
    exact actual_spinWeightedDualRead_nonzero A.volume D.markedWeight D.markedWeight_continuous.measurable
      D.markedWeight_positive g nz (AC.ae_le H)
  change W.topologicalClosure=⊤
  rw [←Submodule.orthogonal_orthogonal_eq_closure,A0,Submodule.bot_orthogonal_eq_top]

#print axioms ActualSpinEndHeightCover.actual_same_compact_transport_and_weighted_ray_force_original_spinor_zero
#print axioms ActualSpinEndHeightCover.actual_marked_compact_Dirac_dense_from_same_transport_and_weighted_ray
end
end EMClassification.Tod3.SpinEnd