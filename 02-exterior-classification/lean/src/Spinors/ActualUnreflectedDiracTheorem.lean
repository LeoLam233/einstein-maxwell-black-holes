import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.SpinActualUniformPhysicalExteriorDiracDensity

/-! Original C30R weighted Dirac density when there are no compact
faces. The genuine one-sided scalar/Dirac book supplies its own
uniform EPlus leakage bound; no separate floor on H(1) or reflected
matter fields enter. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold NNReal InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] [PreconnectedSpace M]
  [IsManifold CutModel ∞ M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_unreflected_Dirac_dense_from_same_original_fields
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (b C : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        SpinClifford.dot d d≤b^2)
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
    (E Z : RestActualSpatialDivergenceField A) (p : M)
    (R' : ℝ) (target : ∀ y : SpaceModel,R'≤‖y‖→y∈(A.chart p).target)
    (height : ∀ y : SpaceModel,R'≤‖y‖→D.height ((A.chart p).symm y)=Real.log ‖y‖)
    (density : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>r^3*actualHorizontalChartDensity (A.metric p) (x r)) atTop (𝓝 1))
    (electric : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>actualNativeElectricCoefficient (A.metric p)
        (actualPhysicalTransportNativeEPlus E Z p) (x r) (x r)) atTop (𝓝 2))
    (e : SpaceModel) (e₁ : ‖e‖=1)
    (t : M→ℝ) (ts : restActualSpatialWrittenSmooth A t) (tR : ∀ x,0≤t x ∧ t x≤1)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (sameSign : ∀ x,G.sigma x=mark x (A.chart x x))
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (endBound : ∀ i,∃ R C : ℝ,0≤C∧∀ x∈D.tail i,R≤D.depth i x→
      |E.pairing D.height x|≤C ∧ |Z.pairing D.height x|≤C) :
    (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤ := by
  obtain ⟨Cfield⟩ := actual_marked_weighted_rays_from_one_uniform_physical_exterior D E Z p
    R' target height (sym p) (pos p) density electric e e₁
  refine D.actual_marked_compact_Dirac_dense_from_same_transport_and_weighted_ray actualSpinAngularMeasure
    F B inverse smooth b C native endVol R Rc R₀ R₀p Rb mark mark1 markLocal frame sym pos E Z Cfield ?_
  intro ξ _ξS _ξD χ τ ψ src v r Ψ srcI srcL
  have ownMark (x : M) : F.coframe x=ᶠ[𝓝 (A.chart x x)]
      (fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y)) := by
    have xt := (A.chart x).map_source (A.memSource x)
    filter_upwards [(A.chart x).open_target.eventually_mem xt,markLocal x (A.chart x x) xt] with y hy hys
    rw [frame x y hy,show mark x y=mark x (A.chart x x) from hys,←sameSign]
  have price := D.actual_unreflected_same_compact_source_pays_own_EPlus_transport F inverse compatible
    t R E Z G ts tR sym pos smooth ownMark endBound C endVol ξ Ψ srcI srcL
  exact ⟨price.1,price.2.2⟩

#print axioms actual_unreflected_Dirac_dense_from_same_original_fields
end
end EMClassification.Tod3.SpinEnd