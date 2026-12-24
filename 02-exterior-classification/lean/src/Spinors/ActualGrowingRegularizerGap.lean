import integration_tod3.SpinActualNormalizedPhysicalCore

/-! C30R's exact elementary regularization gap is paid by τ, on the
same physical spinor and before any compact-core normalization. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_growing_regularizer_square_minus_same_normalized_square
    {U τ : ℝ} (U₀ : 0≤U) (τ₀ : 0<τ) :
    let m := (f U τ)^2
    m-U/m=τ^2/m ∧ 0≤m-U/m ∧ m-U/m≤τ := by
  intro m
  have m₀ : 0<m := sq_pos_of_pos (source_f_positive U₀ τ₀)
  have sm : m=Real.sqrt (U+τ^2) := source_f_square
  have m2 : m^2=U+τ^2 := by rw [sm,Real.sq_sqrt (add_nonneg U₀ (sq_nonneg _))]
  have tm : τ≤m := by
    rw [sm]
    exact Real.le_sqrt_of_sq_le (by linarith only [U₀])
  have eq : m-U/m=τ^2/m := by field_simp [m₀.ne']; nlinarith only [m2]
  rw [eq]
  refine ⟨rfl,div_nonneg (sq_nonneg _) m₀.le,(div_le_iff₀ m₀).mpr ?_⟩
  simpa only [pow_two] using mul_le_mul_of_nonneg_left tm τ₀.le

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_growing_regularizer_gap_same_physical_amplitude
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (x : M) (τ₀ : 0<τ x) :
    let m := (F.markedPhysicalSpinRegularizer τ ψ x)^2
    let Q := F.actualGrowingCoreAmplitude τ ψ x
    m-Q^2=(τ x)^2/m ∧ 0≤m-Q^2 ∧ m-Q^2≤τ x := by
  intro m Q
  let U := F.squaredNorm (ψ x)
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  have z : Q^2=U/m := by
    unfold Q actualGrowingCoreAmplitude markedPhysicalSpinNorm
    rw [Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative _)]
    change F.squaredNorm (F.sectionScale ((f U (τ x))⁻¹) ψ x)=U/m
    rw [F.squaredNorm_same_true_frame p,F.read_sectionScale,actual_true_sqSpin_real_mul,
      ←F.squaredNorm_same_true_frame p (ψ x),inv_pow,div_eq_mul_inv,mul_comm]
    rfl
  rw [z]
  exact actual_growing_regularizer_square_minus_same_normalized_square
    (F.actual_marked_squaredNorm_nonnegative (ψ x)) τ₀

#print axioms actual_growing_regularizer_gap_same_physical_amplitude
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
