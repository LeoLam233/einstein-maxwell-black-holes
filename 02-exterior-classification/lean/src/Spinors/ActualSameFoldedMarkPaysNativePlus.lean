import integration_tod3.SpinActualNativeNormalizedPlusPrice
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt

/-! Read the pointwise native plus-energy from the very same
original folded mixed-spin/Maxwell accounting. The regularizer's
native derivative is transferred as a germ, not just as a value. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_regularizer_germ_is_same_native_growing_regularizer
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x) (τ : M→ℝ)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    (F.markedPhysicalSpinRegularizer τ ψ ∘ (A.chart p).symm)=ᶠ[𝓝 y]
      actualNativeRegSpinF (markedSpinWrittenUnoriented F ψ p σ) (τ ∘ (A.chart p).symm) := by
  filter_upwards [(A.chart p).open_target.eventually_mem hy] with v hv
  change f (F.squaredNorm (ψ ((A.chart p).symm v))) (τ ((A.chart p).symm v))=
    f (sqSpin (markedSpinWrittenUnoriented F ψ p σ v)) (τ ((A.chart p).symm v))
  rw [actual_marked_unoriented_spin_reads_same_growing_square F ψ p v hv σ hσ]

theorem actual_native_frameD_reads_same_scalar_germ
    (h : SpatialCov2) {u v : SpaceModel→ℝ} {y : SpaceModel}
    (e : u=ᶠ[𝓝 y]v) :
    actualNativeFrameD h u y=actualNativeFrameD h v y := by
  change (actualSpinFrame (h y)).transpose.mulVec (fun j=>normCutSpatialPartial u y j)=
    (actualSpinFrame (h y)).transpose.mulVec (fun j=>normCutSpatialPartial v y j)
  congr 1
  funext j
  unfold normCutSpatialPartial
  rw [e.fderiv_eq]

theorem actual_marked_native_plus_from_same_folded_physical_point
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 y](fun t=>actualPhysicalOrientedSpinCoframe σ (A.metric p t)))
    (curv : R ((A.chart p).symm y)=actualNativeFullScalarCurvature (A.metric p) y)
    (E : Tangent) (P : ℝ) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let z := markedSpinWrittenUnoriented F ψ p σ
    let t := τ ∘ (A.chart p).symm
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    F.markedSameSpinBookCost τ R ψ J ((A.chart p).symm y)≤P →
    scalarGradError (v ((A.chart p).symm y))
      (actualNativeFrameD (A.metric p) (v ∘ (A.chart p).symm) y) E≤150*P →
    (∑ i : Ix3,sqSpin (actualNativeNormalizedPlusJet (A.metric p) z t y E i))≤226*P := by
  intro v z t J C G
  let e := A.chart p
  let x := e.symm y
  have xp : x∈e.source := e.map_target hy
  have xy : e x=y := e.right_inv hy
  have H := F.actual_marked_same_physical_open_chart_energy_cost τ R ψ τS τ₀ Ψ smooth sym pos
    p x xp σ hσ (by rw [xy]; exact mark) (by rw [xy]; exact curv)
  rw [show A.chart p x=y from xy] at H
  have C' : actualNativeFrameSpinEnergyCost (A.metric p) z t y≤P := H ▸ C
  have germ := actual_marked_regularizer_germ_is_same_native_growing_regularizer F ψ τ p y hy σ hσ
  have val : v x=actualNativeRegSpinF z t y := germ.eq_of_nhds
  have der : actualNativeFrameD (A.metric p) (v ∘ e.symm) y=
      actualNativeFrameD (A.metric p) (actualNativeRegSpinF z t) y :=
    actual_native_frameD_reads_same_scalar_germ (A.metric p) germ
  have za (j : Fin 2) : ContDiffOn ℝ ∞ (fun x=>z x j) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj (actualSpinSignQuaternion σ))
      (F.writtenSection ψ p) contDiffOn_const (fun _=>contDiffOn_const) (Ψ p) j
  have zd (j : Fin 2) : DifferentiableAt ℝ (fun x=>z x j) y :=
    (((za j) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have td : DifferentiableAt ℝ t y :=
    (((τS p) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have rp : scalarGradError (actualNativeRegSpinF z t y)
      (actualNativeFrameD (A.metric p) (actualNativeRegSpinF z t) y) E≤150*P := by
    rw [←der,←val]
    exact G
  exact actual_native_same_folded_price_pays_normalized_plus_defect (A.metric p) z t y E
    zd td (τ₀ x) P C' rp

#print axioms actual_marked_regularizer_germ_is_same_native_growing_regularizer
#print axioms actual_marked_native_plus_from_same_folded_physical_point
end
end EMClassification.Tod3.SpinEnd
