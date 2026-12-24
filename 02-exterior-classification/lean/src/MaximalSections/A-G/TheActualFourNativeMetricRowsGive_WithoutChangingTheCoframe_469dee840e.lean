import C30RTod5TheOriginalDegenerateGaussianTubeHasAnAbsoluteTemporalClockWithoutAnAuxiliaryAngularDensity
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A four-leg pullback keeps its exact original numerical rows. A
uniform bound on the four entries of each input vector gives an
operator norm bound in that same native coframe. This argument does
not normalize or replace the original metric. -/
theorem c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V→L[ℝ]V→L[ℝ]ℝ) (G : Matrix Ix4 Ix4 ℝ) (w : V→Ix4→ℝ) (K c : ℝ)
    (K₀ : 0≤K) (c₀ : 0≤c)
    (read : ∀ u v,B u v=frameTwoEval G (w u) (w v))
    (row : ∀ i j,|G i j|≤K) (legs : ∀ v i,|w v i|≤c*‖v‖) :
    ‖B‖≤16*K*c^2 := by
  classical
  have b₀ : 0≤16*K*c^2 := by positivity
  apply B.opNorm_le_bound b₀
  intro u
  refine (B u).opNorm_le_bound (mul_nonneg b₀ (norm_nonneg _)) (fun v=>?_)
  rw [Real.norm_eq_abs,read]
  change |∑ j : Ix4,w u j*(∑ i : Ix4,G j i*w v i)|≤_
  have one (j i : Ix4) : |G j i*w v i|≤K*(c*‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (row j i) (legs v i) (abs_nonneg _) K₀
  have first (j : Ix4) : |∑ i : Ix4,G j i*w v i|≤4*(K*(c*‖v‖)) := by
    calc
      _≤∑ i : Ix4,|G j i*w v i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _i : Ix4,K*(c*‖v‖) := Finset.sum_le_sum (fun i _=>one j i)
      _=_ := by simp
  have second (j : Ix4) : |w u j*(∑ i : Ix4,G j i*w v i)|≤(c*‖u‖)*(4*(K*(c*‖v‖))) := by
    rw [abs_mul]
    exact mul_le_mul (legs u j) (first j) (abs_nonneg _) (mul_nonneg c₀ (norm_nonneg _))
  calc
    _≤∑ j : Ix4,|w u j*(∑ i : Ix4,G j i*w v i)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _j : Ix4,(c*‖u‖)*(4*(K*(c*‖v‖))) := Finset.sum_le_sum (fun j _=>second j)
    _=(16*K*c^2*‖u‖)*‖v‖ := by simp [Finset.sum_const]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
