import integration_tod3.SpinActualOuterTrueEPlusConnected
import integration_tod3.PairedFluxActualMovingAngularErnst
import integration_tod3.SpinActualMarkedWeightedDiracDensity

/-! A single genuine registered distinguished end, not a collection
of independently selected rays. Uniform radial positivity and lower
density follow from the same moving-sphere read and give the exact
weighted Hilbert annihilator interface. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold NNReal InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_marked_weighted_rays_from_one_uniform_physical_exterior
    (D : ActualSpinEndHeightCover M I) (E Z : RestActualSpatialDivergenceField A) (p : M)
    (R : ℝ) (target : ∀ y : SpaceModel,R≤‖y‖→y∈(A.chart p).target)
    (height : ∀ y : SpaceModel,R≤‖y‖→D.height ((A.chart p).symm y)=Real.log ‖y‖)
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (density : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>r^3*actualHorizontalChartDensity (A.metric p) (x r)) atTop (𝓝 1))
    (electric : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>actualNativeElectricCoefficient (A.metric p)
        (actualPhysicalTransportNativeEPlus E Z p) (x r) (x r)) atTop (𝓝 2))
    (e : SpaceModel) (e₁ : ‖e‖=1) :
    Nonempty (ActualMarkedWeightedOuterRays D E Z GraphUnitSphere actualSpinAngularMeasure) := by
  let G := fun y=>‖y‖^3*actualHorizontalChartDensity (A.metric p) y
  let P := fun y=>actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y
  obtain ⟨R₁,ρ⟩ := actual_outer_uniform_exterior_from_all_true_moving_spheres (fun y=>(1:ℝ)/2≤G y)
    (fun x rad=>by
      filter_upwards [rad,(density x rad).eventually_const_le (by norm_num : (1:ℝ)/2<1)] with r rr h
      change 1/2≤‖x r‖^3*actualHorizontalChartDensity (A.metric p) (x r)
      rwa [rr]) e e₁
  obtain ⟨R₂,pay⟩ := actual_outer_uniform_exterior_from_all_true_moving_spheres (fun y=>1≤P y)
    (fun x rad=>(electric x rad).eventually_const_le (by norm_num : (1:ℝ)<2)) e e₁
  let r₀ := max 1 (max R (max R₁ R₂))
  have r₀p : 0<r₀ := zero_lt_one.trans_le (le_max_left _ _)
  let s₀ := Real.log r₀
  have s : Real.exp s₀=r₀ := Real.exp_log r₀p
  have tail (y : SpaceModel) (hy : Real.exp s₀≤‖y‖) : y∈(A.chart p).target :=
    target y ((le_max_left _ _).trans ((le_max_right _ _).trans (s ▸ hy)))
  apply actual_marked_weighted_rays_of_one_registered_polar_end D E Z p s₀ tail ?_ ?_ sy po ?_
  · intro y h
    exact ρ y ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (s ▸ h))))
  · intro a t ht
    let y := actualSpinPolarLog (a,t)
    have hy : Real.exp s₀≤‖y‖ := by
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    have board := tail y hy
    have Eq : actualMarkedPolarRayMap A p (a,t)=(A.chart p).symm y := by
      classical
      unfold actualMarkedPolarRayMap nullAreaChartExtension
      exact piecewise_eq_of_mem _ _ _ board
    rw [Eq,height y ((le_max_left _ _).trans ((le_max_right _ _).trans (s ▸ hy))),
      actual_spinPolarLog_radius,Real.log_exp]
  · intro a t ht
    let y := actualSpinPolarLog (a,t)
    have hy : Real.exp s₀≤‖y‖ := by
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    exact pay y ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (s ▸ hy))))

variable [T2Space M] [LocallyCompactSpace M] [PreconnectedSpace M]

theorem actual_marked_Dirac_density_from_one_uniform_physical_exterior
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
  obtain ⟨Cfield⟩ := actual_marked_weighted_rays_from_one_uniform_physical_exterior D E Z p
    R' target height (sym p) (pos p) density electric e e₁
  exact D.actual_marked_compact_Dirac_dense_from_same_transport_and_weighted_ray actualSpinAngularMeasure
    F B inverse smooth b C native endVol R Rc R₀ R₀p Rb mark mark1 markLocal frame sym pos E Z Cfield price

#print axioms actual_marked_weighted_rays_from_one_uniform_physical_exterior
#print axioms actual_marked_Dirac_density_from_one_uniform_physical_exterior
end
end EMClassification.Tod3.SpinEnd