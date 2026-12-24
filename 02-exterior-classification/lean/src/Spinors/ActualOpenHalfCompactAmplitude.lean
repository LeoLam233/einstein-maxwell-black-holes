import integration_tod3.SpinActualOpenHalfMeasure
import integration_tod3.SpinActualMarkedCompactSameAmplitude

/-! On each true open half of the reflected geometry the same
compact Dirac sequence forces the scalar amplitude equation.
Only the metric and the spinor are smooth across a seam. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_true_half_only_compact_tests_force_same_amplitude
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (W : Set M) (Wo : IsOpen W)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (ψs : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E : M→SpaceModel→Tangent)
    (EC : ∀ p i,ContinuousOn (fun y=>E p y i) (A.halfWrittenTarget W p))
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (r : ℕ→M→ℝ) (rI : ∀ n,IntegrableOn (r n) W A.volume)
    (rL : Tendsto (fun n=>∫ x in W,r n x ∂A.volume) atTop (𝓝 0))
    (rread :
      let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
      let τ := D.markedRegularizer
      let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
      ∀ n p y,y∈A.halfWrittenTarget W p→
        r n ((A.chart p).symm y)=
          sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (v n ∘ (A.chart p).symm) y-
            v n ((A.chart p).symm y) • E p y)) :
    ∀ p y,y∈A.halfWrittenTarget W p→
      actualNativeFrameD (A.metric p) ((fun x=>F.squaredNorm (ξ x)) ∘ (A.chart p).symm) y=
        (2*F.squaredNorm (ξ ((A.chart p).symm y))) • E p y := by
  intro p y hy
  let e := A.chart p
  let O := A.halfWrittenTarget W p
  let X := fun z=>F.squaredNorm (ξ z)
  let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
  let τ := D.markedRegularizer
  let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
  let z := F.writtenSection ξ p
  let Zₙ := fun n=>F.writtenSection (ψ n) p
  let u := fun n=>τ n ∘ e.symm
  let V := fun n=>actualNativeRegSpinF (Zₙ n) (u n)
  let ν := A.halfTargetMeasure W p
  have Oo : IsOpen O := A.halfWrittenTarget_open W Wo p
  let _ : ν.IsOpenPosMeasure := (A.halfTargetMeasure_is_true_open_half_chart_measure W Wo p).1
  have inTarget : O⊆e.target := inter_subset_left
  have wS : ∀ p,ContDiffOn ℝ ∞ (fun x=>(D.markedWeight ((A.chart p).symm x):ℝ))
      (A.chart p).target := D.markedWeight_written_smooth inverse
  have ts (n : ℕ) : ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
    fun j=>contDiffOn_const.mul (wS j)
  have rn (n : ℕ) (x : M) (hx : x∈W) : 0≤r n x := by
    let j := A.chart x
    have ht : j x∈A.halfWrittenTarget W x := by
      refine ⟨j.map_source (A.memSource x),?_⟩
      change j.symm (j x)∈W
      rwa [j.left_inv (A.memSource x)]
    have H := rread n x (j x) ht
    rw [j.left_inv (A.memSource x)] at H
    rw [H]
    exact norm_sq3_nonneg _
  obtain ⟨qI,qL⟩ := A.actual_physical_half_read_smaller_nonnegative_budget W Wo p r rI rn rL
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
  have actual (n : ℕ) (x : O) :
      (r n ∘ A.halfPhysicalRead W p) x=
        sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E p x) := by
    change r n (e.symm x)=_
    rw [rread n p x x.property]
    change sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (v n ∘ e.symm) x-
      ((v n ∘ e.symm) x) • E p x)=_
    rw [frame n x (inTarget x.property),Vread n x (inTarget x.property)]
  have qI' (n : ℕ) : Integrable (fun x : O=>
      sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E p x)) ν :=
    (qI n).congr (Eventually.of_forall (actual n))
  have qL' : Tendsto (fun n=>∫ x : O,
      sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (V n) x-(V n x) • E p x) ∂ν) atTop (𝓝 0) := by
    apply qL.congr
    intro n
    exact integral_congr_ae (Eventually.of_forall (actual n))
  have C := actual_native_compact_flux_controls_original_smooth_squared_amplitude Oo
    (A.metric p) (fun i j=>(A.metricSmooth p i j).mono inTarget)
    (fun _ h=>sym p _ (inTarget h)) (fun _ h=>pos p _ (inTarget h)) z Zₙ u
    (fun i=>(ξs p i).mono inTarget) (fun n i=>(ψs n p i).mono inTarget)
    (fun n=>(ts n p).mono inTarget) (fun n a _=>D.actual_markedRegularizer_positive n (e.symm a))
    (fun a h=>D.actual_marked_spin_cutoff_eventually_same_chart_germ F ξ p a (inTarget h))
    (fun a h=>(D.actual_same_marked_regularizer_written_value_and_gradient_vanish p a (wS p) (inTarget h)).1)
    (fun a h=>(D.actual_same_marked_regularizer_written_value_and_gradient_vanish p a (wS p) (inTarget h)).2)
    (E p) (EC p) ν qI' qL' y hy
  have K : X ∘ e.symm=ᶠ[𝓝 y](fun a=>sqSpin (z a)) :=
    (e.open_target.eventually_mem (inTarget hy)).mono (fun a ha=>F.squaredNorm_writtenSection ξ p a ha)
  change actualNativeFrameD (A.metric p) (X ∘ e.symm) y=(2*(X ∘ e.symm) y) • E p y
  rw [K.eq_of_nhds]
  unfold actualNativeFrameD normCutSpatialPartial at C ⊢
  rwa [K.fderiv_eq]

#print axioms ActualSpinEndHeightCover.actual_true_half_only_compact_tests_force_same_amplitude
end
end EMClassification.Tod3.SpinEnd