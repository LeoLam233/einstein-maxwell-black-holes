import integration_tod3.SpinActualMarkedAnnularEnergy
import integration_tod3.SpinActualMarkedHeightCutoffs

/-! The two actual regularizing terms in C30R cost only the
same physical weight budget. This estimate is pointwise in the
same bundle and metric, before any scalar-current subtraction. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization SpinEnd
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_constant_times_scalar_grad
    (F : ActualC30RMarkedSpinLift A) (p : M) (u : SpaceModel→ℝ) (x : SpaceModel)
    (k : ℝ) (du : DifferentiableAt ℝ u x) :
    F.nativeScalarGradient p (fun y=>k*u y) x=k • F.nativeScalarGradient p u x := by
  have d : HasDerivAt (fun y : ℝ=>k*y) k (u x) := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (u x)).const_mul k
  exact F.actual_marked_scalar_gradient_reads_chain p u (fun y=>k*y) x k du d

theorem actual_marked_regularizing_source_same_scalar_density
    (F : ActualC30RMarkedSpinLift A) (χ weight curvature : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x) (ε B : ℝ) (ε₀ : 0<ε) (B₀ : 0≤B)
    (wS : SmoothRealScalar A weight) (w₀ : ∀ x,0<weight x)
    (curv : ∀ x,curvature x≤B) (x : M) :
    let ψ := F.actualSquaredCutoffTest χ ξ
    let τ := fun y=>ε*weight y
    let a := 1/(f (F.squaredNorm (ψ x)) (τ x))^2
    let dτ := F.actualOwnScalarGradient τ x
    let dw := F.actualOwnScalarGradient weight x
    a*(2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot dτ dτ+curvature x/2*(τ x)^2)≤
      2*F.markedRegularizedCutoffDiracEnergy χ τ ξ x+
      (2+B)*ε*(weight x+dot dw dw/weight x) := by
  intro ψ τ a dτ dw
  let w := weight x
  let U := F.squaredNorm (ψ x)
  let D := dot dw dw
  let Z := F.squaredNorm (F.physicalDirac ψ x)
  have wp : 0<w := w₀ x
  have τp : 0<τ x := mul_pos ε₀ wp
  have Up : 0≤U := by
    rw [show U=sqSpin (F.read ⟨x,A.memSource x⟩ (ψ x)) from F.squaredNorm_same_true_frame ⟨x,A.memSource x⟩ _]
    unfold sqSpin hRe
    nlinarith only [sq_nonneg ((F.read ⟨x,A.memSource x⟩ (ψ x)) 0).re,
      sq_nonneg ((F.read ⟨x,A.memSource x⟩ (ψ x)) 0).im,
      sq_nonneg ((F.read ⟨x,A.memSource x⟩ (ψ x)) 1).re,
      sq_nonneg ((F.read ⟨x,A.memSource x⟩ (ψ x)) 1).im]
  have a₀ : 0≤a := div_nonneg zero_le_one (sq_nonneg _)
  have cap : a≤1/(ε*w) := (source_regularization_bounds Up τp).2.1
  have D₀ : 0≤D := by
    unfold D dot
    nlinarith only [sq_nonneg (dw 0),sq_nonneg (dw 1),sq_nonneg (dw 2)]
  let e := A.chart x
  let y := e x
  have yT : y∈e.target := e.map_source (A.memSource x)
  have wd := (((wS x) y yT).contDiffAt (e.open_target.mem_nhds yT)).differentiableAt (by simp)
  have dE : dτ=ε • dw :=
    F.actual_marked_constant_times_scalar_grad x (weight ∘ e.symm) y ε wd
  have sqE : dot dτ dτ=ε^2*D := by rw [dE,actual_marked_gradient_square_smul]
  have A : a*((4/3)*(ε^2*D))≤(4/3)*ε*(D/w) := by
    refine (mul_le_mul_of_nonneg_right cap (by positivity : 0≤(4/3)*(ε^2*D))).trans_eq ?_
    field_simp [ε₀.ne',wp.ne']
  have B' : a*(curvature x/2*(τ x)^2)≤(B/2)*ε*w := calc
    _≤a*(B/2*(τ x)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [curv x]) (sq_nonneg _)) a₀
    _≤(1/(ε*w))*(B/2*(τ x)^2) := mul_le_mul_of_nonneg_right cap (by positivity)
    _=(B/2)*ε*w := by
      change (1/(ε*w))*(B/2*(ε*w)^2)=_
      field_simp [ε₀.ne',wp.ne']
  have endA : (4/3)*ε*(D/w)≤(2+B)*ε*(D/w) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [B₀]) ε₀.le)
      (div_nonneg D₀ wp.le)
  have endB : (B/2)*ε*w≤(2+B)*ε*w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [B₀]) ε₀.le) wp.le
  have term : F.markedRegularizedCutoffDiracEnergy χ τ ξ x=a*Z := by
    dsimp only [markedRegularizedCutoffDiracEnergy,a,U,Z,ψ]
    ring
  rw [sqE,term,mul_add,mul_add]
  change a*(2*Z)+a*((4/3)*(ε^2*D))+a*(curvature x/2*(τ x)^2)≤
    2*(a*Z)+(2+B)*ε*(w+D/w)
  nlinarith only [A.trans endA,B'.trans endB]

#print axioms actual_marked_regularizing_source_same_scalar_density
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
