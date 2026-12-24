import integration_tod3.SpinActualMarkedCutoffPrice
import integration_tod3.SpinActualConnectedAnnihilatorErasure
import integration_tod3.SpinActualNativeSpinGradU

/-! The regularized amplitude used by the compact/growing
arguments is the norm of the very same normalized physical
spinor. Both its smoothness and the pointwise cutoff limit are
recorded before compactness, without a nonzero-spinor premise. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedPhysicalSpinNorm (F : ActualC30RMarkedSpinLift A) (ξ : ∀ x,F.PhysicalFiber x) (x : M) : ℝ :=
  Real.sqrt (F.squaredNorm (ξ x))

def markedPhysicalSpinRegularizer (F : ActualC30RMarkedSpinLift A)
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (x : M) : ℝ :=
  f (F.squaredNorm (ψ x)) (τ x)

def markedPhysicalNormalizedSpinor (F : ActualC30RMarkedSpinLift A)
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) : ∀ x,F.PhysicalFiber x :=
  F.sectionRealMul (fun x=>(F.markedPhysicalSpinRegularizer τ ψ x)⁻¹) ψ

theorem actual_marked_squaredNorm_nonnegative
    (F : ActualC30RMarkedSpinLift A) {x : M} (ψ : F.PhysicalFiber x) : 0≤F.squaredNorm ψ := by
  let c : WrittenChart A x := ⟨x,A.memSource x⟩
  rw [F.squaredNorm_same_true_frame c]
  let z := F.read c ψ
  change 0≤sqSpin z
  unfold sqSpin hRe
  nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]

theorem actual_marked_norm_smooth_square
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) :
    SmoothRealScalar A (fun x=>F.squaredNorm (ψ x)) := by
  intro p
  let w := F.writtenSection ψ p
  have E : ContDiffOn ℝ ∞ (fun y=>sqSpin (w y)) (A.chart p).target :=
    actual_native_hRe_components_smooth (A.chart p).target w w (Ψ p) (Ψ p)
  exact E.congr (fun y hy=>F.squaredNorm_writtenSection ψ p y hy)

theorem actual_marked_positive_regularizer_written_smooth
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ) :
    SmoothRealScalar A (F.markedPhysicalSpinRegularizer τ ψ) ∧
      SmoothRealScalar A (fun x=>(F.markedPhysicalSpinRegularizer τ ψ x)⁻¹) := by
  have R (x : M) : 0<F.markedPhysicalSpinRegularizer τ ψ x :=
    source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ x)) (τ₀ x)
  have S : SmoothRealScalar A (F.markedPhysicalSpinRegularizer τ ψ) := by
    intro p
    let t := fun y=>τ ((A.chart p).symm y)
    let U := fun y=>F.squaredNorm (ψ ((A.chart p).symm y))
    have U₀ (y : SpaceModel) : 0<U y+(t y)^2 := add_pos_of_nonneg_of_pos
      (F.actual_marked_squaredNorm_nonnegative _) (sq_pos_of_pos (τ₀ _))
    have C : ContDiffOn ℝ ∞ (fun y=>U y+(t y)^2) (A.chart p).target :=
      (F.actual_marked_norm_smooth_square ψ Ψ p).add ((τS p).pow 2)
    exact (C.sqrt (fun y _=>(U₀ y).ne')).sqrt (fun y _=>(Real.sqrt_pos.mpr (U₀ y)).ne')
  exact ⟨S,fun p=>(S p).inv (fun y _=>(R ((A.chart p).symm y)).ne')⟩

theorem actual_marked_normalized_spinor_smooth
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ) :
    F.SmoothSection (F.markedPhysicalNormalizedSpinor τ ψ) := by
  have C := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).2
  intro p a
  exact ((C p).smul (Ψ p a)).congr (fun y hy=>
    congrFun (F.writtenSection_realMul_in_target (fun x=>(F.markedPhysicalSpinRegularizer τ ψ x)⁻¹)
      ψ p hy) a)

theorem actual_marked_normalized_spinor_norm_is_true_mass
    (F : ActualC30RMarkedSpinLift A) (χ τ : ℕ→M→ℝ) (ξ : ∀ x,F.PhysicalFiber x)
    (n : ℕ) (x : M) :
    let ψ := F.actualSquaredCutoffTest (χ n) ξ
    F.squaredNorm (F.markedPhysicalNormalizedSpinor (τ n) ψ x)=
      actualCutoffNormalizedMass (F.markedPhysicalSpinNorm ξ) χ τ n x := by
  intro ψ
  let c : WrittenChart A x := ⟨x,A.memSource x⟩
  let U := F.squaredNorm (ψ x)
  change F.squaredNorm (F.sectionScale (f U (τ n x))⁻¹ ψ x)=_
  rw [F.squaredNorm_same_true_frame c,F.read_sectionScale,actual_true_sqSpin_real_mul,
    ←F.squaredNorm_same_true_frame c (ψ x),inv_pow,mul_comm]
  change U*((f U (τ n x))^2)⁻¹=_
  have Ue : U=(χ n x)^4*(F.markedPhysicalSpinNorm ξ x)^2 := by
    unfold markedPhysicalSpinNorm
    rw [Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative (ξ x))]
    exact F.actual_squaredCutoffTest_fibre_norm (χ n) ξ x
  rw [Ue]
  rfl

theorem actual_marked_normalized_cutoff_amplitude_tends_to_same_physical_norm
    (F : ActualC30RMarkedSpinLift A) (χ τ : ℕ→M→ℝ) (ξ : ∀ x,F.PhysicalFiber x)
    (χ₀ : ∀ n x,|χ n x|≤1) (τ₀ : ∀ n x,0<τ n x) (x : M)
    (χlim : ∀ᶠ n in atTop,χ n x=1) (τlim : Tendsto (fun n=>τ n x) atTop (𝓝 0)) :
    Tendsto (fun n=>F.squaredNorm (F.markedPhysicalNormalizedSpinor (τ n)
      (F.actualSquaredCutoffTest (χ n) ξ) x)) atTop (𝓝 (F.markedPhysicalSpinNorm ξ x)) := by
  simp_rw [F.actual_marked_normalized_spinor_norm_is_true_mass χ τ ξ]
  exact actual_cutoffNormalizedMass_pointwise (F.markedPhysicalSpinNorm ξ) χ τ
    (fun _=>Real.sqrt_nonneg _) χ₀ τ₀ x χlim τlim

#print axioms actual_marked_normalized_spinor_smooth
#print axioms actual_marked_normalized_spinor_norm_is_true_mass
#print axioms actual_marked_normalized_cutoff_amplitude_tends_to_same_physical_norm
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
