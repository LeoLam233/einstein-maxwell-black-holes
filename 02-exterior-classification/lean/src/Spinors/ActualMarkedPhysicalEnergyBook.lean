import integration_tod3.SpinActualMarkedGlobalEnergyCurrent
import integration_tod3.SpinActualNativeSameOpenChartEnergy
import integration_tod3.PairedFluxActualPhysicalBookSwitch

/-! §8: the localized spin-energy book is now expressed on the
same marked physical section. The pointwise cost is read from
the exact spin jet, and its scalar value is determined by the
physical source, true scalar curvature and true global current. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 RestHarmonic SwitchedFlux SpinRegularization
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedSameSpinBookSource
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (x : M) : ℝ :=
  let f := F.markedPhysicalSpinRegularizer τ ψ x
  let dτ := F.actualOwnScalarGradient τ x
  (1/f^2)*(2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot dτ dτ+R x/2*(τ x)^2)

def markedSameSpinBookCost
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (J : RestActualSpatialDivergenceField A) (x : M) : ℝ :=
  let f := F.markedPhysicalSpinRegularizer τ ψ
  let df := F.actualOwnScalarGradient f x
  F.markedSameSpinBookSource τ R ψ x+J.divergence x-(4*dot df df+R x/2*(f x)^2)

theorem actual_marked_same_physical_open_chart_energy_cost
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p x : M) (px : x∈(A.chart p).source)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun t=>actualPhysicalOrientedSpinCoframe σ (A.metric p t)))
    (markR : R x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x)) :
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let z := fun w=>nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ)) (F.writtenSection ψ p w)
    F.markedSameSpinBookCost τ R ψ J x=
      actualNativeFrameSpinEnergyCost (A.metric p) z (τ ∘ (A.chart p).symm) (A.chart p x) := by
  intro J z
  let e := A.chart p
  let y := e x
  let h := A.metric p
  let f := F.markedPhysicalSpinRegularizer τ ψ
  let t := τ ∘ e.symm
  let f₀ := actualNativeRegSpinF z t
  let L := actualSpinSignQuaternion σ
  have s2 : σ*σ=1 := by rcases hσ with u|u <;> norm_num [u]
  have Lu := (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1
  have yT := e.map_source px
  have sy (u : SpaceModel) (hu : u∈e.target) (a b : Ix3) : h u a b=h u b a :=
    congrFun (congrFun (sym p u hu) b) a
  have inv (w : SpaceModel) : nativeSpinQAction L (z w)=F.writtenSection ψ p w :=
    (actual_c30r_spin_quaternion_inverse_action L Lu (F.writtenSection ψ p w)).1
  have Z (a : Fin 2) : ContDiffOn ℝ ∞ (fun w=>z w a) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj L)
      (F.writtenSection ψ p) contDiffOn_const (fun _=>contDiffOn_const) (Ψ p) a
  have t₀ : 0<t y := by
    change 0<τ (e.symm (e x))
    rw [e.left_inv px]
    exact τ₀ x
  have J0 := actual_native_same_spin_energy_on_open_chart e.target e.open_target h y yT
    (A.metricSmooth p) sy (pos p) z Z t (τS p) t₀
  dsimp only at J0
  have FG : (f ∘ e.symm)=ᶠ[𝓝 y] f₀ := by
    filter_upwards [e.open_target.eventually_mem yT] with w wT
    have A := F.squaredNorm_writtenSection ψ p w wT
    change F.squaredNorm (ψ (e.symm w))=sqSpin (F.writtenSection ψ p w) at A
    change SpinRegularization.f (F.squaredNorm (ψ (e.symm w))) (τ (e.symm w))=
      SpinRegularization.f (sqSpin (z w)) (τ (e.symm w))
    rw [A,←inv w,actual_c30r_spin_quaternion_norm,Lu,one_mul]
  have P : f x=f₀ y := by
    have L := FG.self_of_nhds
    change f (e.symm (e x))=f₀ y at L
    rwa [e.left_inv px] at L
  have fd : actualNativeFrameD h (f ∘ e.symm) y=actualNativeFrameD h f₀ y := by
    unfold actualNativeFrameD
    congr 1
    funext i
    unfold normCutSpatialPartial
    rw [FG.fderiv_eq]
  obtain ⟨E,_⟩ := F.actual_marked_frameGamma_of_constant_orientation p yT σ s2 sy (pos p) mark
  have D₀ := F.actual_marked_nativeScalarGradient_is_oriented_canonical p y (f ∘ e.symm) σ E
  have DX := F.actual_marked_scalar_gradient_square_reads_same_actual_chart f
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1 (A.memSource x) px
  change dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)=
    dot (F.nativeScalarGradient p (f ∘ e.symm) y) (F.nativeScalarGradient p (f ∘ e.symm) y) at DX
  rw [D₀,actual_orientation_diagonal_preserves_gradient_dot σ s2,fd] at DX
  have SR := F.actual_written_canonical_energy_source_is_same_marked_section smooth ψ Ψ τ px
    σ hσ sy (pos p) mark τS
  change actualNativeFrameSpinEnergySource h z t y=
    (1/(f x)^2)*(2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot (F.actualOwnScalarGradient τ x)
      (F.actualOwnScalarGradient τ x)+actualNativeFullScalarCurvature h y/2*(τ x)^2) at SR
  rw [←markR] at SR
  have JG : (fun w i=>J.vector p w i)=ᶠ[𝓝 y]actualNativeSpinEnergyCurrent h z t := by
    filter_upwards [e.open_target.eventually_mem yT,eventually_eventually_nhds.2 mark] with w wT wm
    exact F.actual_markedEnergyVector_reads_native_energy_current τ ψ Ψ p wT σ hσ sy (pos p) wm
  have DJ := actual_native_intrinsic_divergence_on_same_germ
    (Filter.EventuallyEq.rfl : h=ᶠ[𝓝 y] h) JG
  rw [actual_intrinsic_read_from_real_vector J sym p y yT] at DJ
  change J.divergence (e.symm (e x))=_ at DJ
  rw [e.left_inv px] at DJ
  unfold markedSameSpinBookCost
  change F.markedSameSpinBookSource τ R ψ x+J.divergence x-
    (4*dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)+R x/2*(f x)^2)=_
  change actualNativeFrameSpinEnergySource h z t y=F.markedSameSpinBookSource τ R ψ x at SR
  rw [←SR,DX,markR,P,DJ]
  linarith only [J0]

#print axioms actual_marked_same_physical_open_chart_energy_cost
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford