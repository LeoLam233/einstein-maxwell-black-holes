import integration_tod3.SpinActualMarkedCompactAmplitudeData
import integration_tod3.SpinActualNativeSmoothAmplitudeObservation
import integration_tod3.SpinActualNativeChartVolumeRestriction
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualNativeSquaredAmplitudePropagation

/-! The independently controlled error of the original compact
Dirac test is observed in each actual spatial chart of the same
half, with its actual metric and volume. This gives the smooth
global squared amplitude equation without compactness extraction. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinRegularization
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_same_compact_tests_recover_squared_amplitude_equation
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (ψs : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V) :
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let τ := D.markedRegularizer
    let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let r := fun n=>actualPhysicalTransportSquare (v n) E Z
    (∀ n,Integrable (r n) A.volume) →
    Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0) →
    ∀ p y,y∈(A.chart p).target→
      actualNativeFrameD (A.metric p) ((fun x=>F.squaredNorm (ξ x)) ∘ (A.chart p).symm) y=
        (2*F.squaredNorm (ξ ((A.chart p).symm y))) • actualPhysicalTransportNativeEPlus E Z p y := by
  intro ψ τ v r rI rL p y hy
  let e := A.chart p
  let X := fun z=>F.squaredNorm (ξ z)
  let z := F.writtenSection ξ p
  let Zₙ := fun n=>F.writtenSection (ψ n) p
  let u := fun n=>τ n ∘ e.symm
  let V := fun n=>actualNativeRegSpinF (Zₙ n) (u n)
  let E₀ := actualPhysicalTransportNativeEPlus E Z p
  let ν := A.physicalTargetMeasure p
  let _ : ν.IsOpenPosMeasure := A.physicalTargetMeasure_open_positive p
  have wS : ∀ p,ContDiffOn ℝ ∞ (fun x=>(D.markedWeight ((A.chart p).symm x):ℝ))
      (A.chart p).target := D.markedWeight_written_smooth inverse
  have ts (n : ℕ) : ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
    fun j=>contDiffOn_const.mul (wS j)
  have vs (n : ℕ) : restActualSpatialWrittenSmooth A (v n) :=
    (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n)
      (ts n) (D.actual_markedRegularizer_positive n) (ψs n)).1
  have pR (n : ℕ) (x : M) : 0≤r n x := by
    change 0≤actualPhysicalTransportSquare (v n) E Z x
    rw [actual_physicalTransportSquare_from_native_frame (v n) (vs n) E Z x x
      (A.memSource x) (sym x _ ((A.chart x).map_source (A.memSource x)))
      (pos x _ ((A.chart x).map_source (A.memSource x)))]
    exact PairedGeometry.norm_sq3_nonneg _
  obtain ⟨qI,qL⟩ := A.actual_physical_chart_restrict_nonnegative_budget p r rI pR rL
  have Vread (n : ℕ) (a : SpaceModel) (ha : a∈e.target) : (v n ∘ e.symm) a=V n a := by
    unfold v V actualNativeRegSpinF ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    change f (F.squaredNorm (ψ n (e.symm a))) (τ n (e.symm a))=
      f (sqSpin (Zₙ n a)) (τ n (e.symm a))
    rw [F.squaredNorm_writtenSection (ψ n) p a ha]
  have frame (n : ℕ) (a : SpaceModel) (ha : a∈e.target) :
      actualNativeFrameD (A.metric p) (v n ∘ e.symm) a=actualNativeFrameD (A.metric p) (V n) a := by
    have K : (v n ∘ e.symm)=ᶠ[𝓝 a]V n := (e.open_target.eventually_mem ha).mono (Vread n)
    unfold actualNativeFrameD normCutSpatialPartial
    rw [K.fderiv_eq]
  have actual (n : ℕ) (x : e.target) :
      (r n ∘ A.physicalTargetRead p) x=
        PairedGeometry.sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E₀ x) := by
    let a := (x:SpaceModel)
    let x₀ := e.symm a
    have hp : x₀∈e.source := e.map_target x.property
    have id : e x₀=a := e.right_inv x.property
    have sy : ∀ i j,A.metric p (e x₀) i j=A.metric p (e x₀) j i :=
      sym p _ (e.map_source hp)
    have po : ∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p (e x₀)) V :=
      pos p _ (e.map_source hp)
    have H := actual_physicalTransportSquare_from_native_frame (v n) (vs n) E Z p x₀ hp sy po
    dsimp only at H
    change actualPhysicalTransportSquare (v n) E Z x₀=_
    rw [H,id,frame n a x.property,←Vread n a x.property]
    rfl
  have qI' (n : ℕ) : Integrable (fun x : e.target=>
      PairedGeometry.sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E₀ x)) ν :=
    (qI n).congr (Eventually.of_forall (actual n))
  have qL' : Tendsto (fun n=>∫ x : e.target,
      PairedGeometry.sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E₀ x) ∂ν) atTop (𝓝 0) := by
    apply qL.congr
    intro n
    exact integral_congr_ae (Eventually.of_forall (actual n))
  have C := actual_native_compact_flux_controls_original_smooth_squared_amplitude e.open_target
    (A.metric p) (A.metricSmooth p) (sym p) (pos p) z Zₙ u (ξs p) (fun n=>ψs n p)
    (fun n=>ts n p) (fun n a _=>D.actual_markedRegularizer_positive n (e.symm a))
    (fun a ha=>D.actual_marked_spin_cutoff_eventually_same_chart_germ F ξ p a ha)
    (fun a ha=>(D.actual_same_marked_regularizer_written_value_and_gradient_vanish p a (wS p) ha).1)
    (fun a ha=>(D.actual_same_marked_regularizer_written_value_and_gradient_vanish p a (wS p) ha).2)
    E₀ (fun i=>actual_physicalTransportNativeEPlus_continuous_on E Z p i (sym p) (pos p)) ν qI' qL' y hy
  have K : X ∘ e.symm=ᶠ[𝓝 y](fun a=>sqSpin (z a)) :=
    (e.open_target.eventually_mem hy).mono (fun a ha=>F.squaredNorm_writtenSection ξ p a ha)
  change actualNativeFrameD (A.metric p) (X ∘ e.symm) y=(2*(X ∘ e.symm) y) • E₀ y
  rw [K.eq_of_nhds]
  unfold actualNativeFrameD normCutSpatialPartial at C ⊢
  rwa [K.fderiv_eq]

#print axioms ActualSpinEndHeightCover.actual_same_compact_tests_recover_squared_amplitude_equation
end
end EMClassification.Tod3.SpinEnd