import C30RTod5TheActualChargedCylindricalNormalModelPaysItsWholePositiveScreenAndExactTemporalDualInTheSameTravelFrame

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- A finite primitive metric error in four real coordinates remains
a true full Gram error in the same bounded coframe; every diagonal
and mixed slot, not merely the sign of the time component, is
controlled. This permits the actual ADM interpolation, which is not
a convex interpolation of unrestricted Lorentz matrices. -/
theorem c30rTod5_one_bounded_actual_four_column_frame_reads_the_full_uniform_gram_error_of_its_same_two_native_tensors
    (G H:Cov2)(z:E)(A:Ix4→E)(C b:ℝ)(cp:0≤C)
    (size:∀i j:Ix4,|A i j|≤C)(err:∀i j:Ix4,|G z i j-H z i j|≤b):
    let raw:C30RTod5AnnulusTensor:=fun i j=>chartB G z (A i) (A j)
    let model:C30RTod5AnnulusTensor:=fun i j=>chartB H z (A i) (A j)
    dist raw model ≤ 16 * b * C ^ 2 := by
  intro raw model
  rw [dist_eq_norm]
  have bp:0≤b:=(abs_nonneg _).trans (err 0 0)
  apply (Matrix.norm_le_iff (show 0≤(16:ℝ)*b*C ^ 2 by positivity)).mpr
  intro i j
  rw [Real.norm_eq_abs]
  change |chartB G z (A i) (A j)-chartB H z (A i) (A j)|≤_
  have sum:chartB G z (A i) (A j)-chartB H z (A i) (A j)=
      ∑ k:Ix4,∑ l:Ix4,(G z k l-H z k l)*(A i k*A j l):=by
    simp only [chartB_eval,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [sum]
  calc
    _≤∑ k:Ix4,|∑ l:Ix4,(G z k l-H z k l)*(A i k*A j l)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑ k:Ix4,∑ l:Ix4,|(G z k l-H z k l)*(A i k*A j l)|:=
      Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs ..)
    _≤∑ k:Ix4,∑ l:Ix4,b*(C*C):=by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_mul]
      exact mul_le_mul (err k l) (mul_le_mul (size i k) (size j l) (abs_nonneg _) cp)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (err k l))
    _=16*b*(C ^ 2):=by simp [Finset.sum_const] <;> ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_bounded_actual_four_column_frame_reads_the_full_uniform_gram_error_of_its_same_two_native_tensors
