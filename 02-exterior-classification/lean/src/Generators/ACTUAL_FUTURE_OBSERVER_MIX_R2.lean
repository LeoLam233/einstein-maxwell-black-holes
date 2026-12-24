import DOC_ACTUAL_FAR_NORMAL_TIME_SIGN_R2

open Set
open scoped BigOperators
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Finite partition of unity of genuine local future timelike observers
is again a future timelike observer for the same physical metric. -/
theorem horizon_actual_future_observer_finite_positive_mix
    (g : MetricField M) (hLor : LorentzSignature g) (V : (x : M) → TVec x) (p : M)
    (hV : g p (V p) (V p) < 0)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (W : ι → TVec p)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hP : ∃ i ∈ s, 0 < a i)
    (hW : ∀ i ∈ s, FutureTimelike g V p (W i)) :
    FutureTimelike g V p (∑ i ∈ s,a i • W i) := by
  classical
  let X := fun i => a i • W i
  let Z := ∑ i ∈ s,X i
  obtain ⟨k,hks,hk⟩ := hP
  have hR (i j : ι) : g p (X i) (X j) = (a i*a j)*g p (W i) (W j) := by
    simp only [X,map_smul,smul_apply,smul_eq_mul]
    ring
  have hCross (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : g p (X i) (X j) ≤ 0 := by
    rw [hR]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i hi) (ha j hj))
      (actualFuturePair_negative g hLor V p _ _ hV (hW i hi) (hW j hj)).le
  have hkk : g p (X k) (X k) < 0 := by
    rw [hR]
    exact mul_neg_of_pos_of_neg (mul_pos hk hk) (hW k hks).1
  have hRow (i : ι) (hi : i ∈ s) : ∑ j ∈ s,g p (X i) (X j) ≤ 0 := Finset.sum_nonpos (hCross i hi)
  have hRowk : ∑ j ∈ s,g p (X k) (X j) < 0 := by
    have h := Finset.sum_lt_sum (g := fun _ : ι => (0:ℝ)) (hCross k hks) ⟨k,hks,hkk⟩
    simpa only [Finset.sum_const_zero] using h
  have hSq : g p Z Z = ∑ i ∈ s,∑ j ∈ s,g p (X i) (X j) := by
    simp only [Z,map_sum,sum_apply]
    rw [Finset.sum_comm]
  have hTime (i : ι) : g p (X i) (V p) = a i*g p (W i) (V p) := by
    simp only [X,map_smul,smul_apply,smul_eq_mul]
  change g p Z Z < 0 ∧ g p Z (V p) < 0
  constructor
  · rw [hSq]
    have h := Finset.sum_lt_sum (g := fun _ : ι => (0:ℝ)) hRow ⟨k,hks,hRowk⟩
    simpa only [Finset.sum_const_zero] using h
  · simp only [Z,map_sum,sum_apply,hTime]
    have hNon i hi := mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hW i hi).2.le
    have hStrict := mul_neg_of_pos_of_neg hk (hW k hks).2
    have h := Finset.sum_lt_sum (g := fun _ : ι => (0:ℝ)) hNon ⟨k,hks,hStrict⟩
    simpa only [Finset.sum_const_zero] using h
end EMClassification
#print axioms EMClassification.horizon_actual_future_observer_finite_positive_mix