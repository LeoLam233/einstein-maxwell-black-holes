import TOD4_GRAPH_ACTUAL_OUTER_SMOOTH_PADDED_TRUNCATION_TEST_R4
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Integrate the sharp sign threshold only after taking the limit
of legitimate smooth tests. Both are paired with exactly the same
physical flux. The source is not smoothed or otherwise modified. -/
theorem actualOuter_same_smooth_test_null_flux_limits_to_original_sharp_test
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u P : X→ℝ) (U : Measurable u) (I : Integrable P μ)
    (B : ℝ) (B0 : 0<B)
    (zero : ∀ n : ℕ,(∫ x,actualOuterSmoothTruncationMultiplier B
      (1/((n:ℝ)+1)) (u x)*P x ∂μ)=0) :
    (∫ x, (if B < |u x| then P x else 0) ∂μ)=0 := by
  let e := fun n : ℕ=>1/((n:ℝ)+1)
  let q := fun n x=>actualOuterSmoothTruncationMultiplier B (e n) (u x)*P x
  let q₀ := fun x=>if B < |u x| then P x else 0
  have e0 (n : ℕ) : 0<e n := by unfold e; positivity
  have eL : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have qm (n : ℕ) : AEStronglyMeasurable (q n) μ := by
    have H : Continuous (actualOuterSmoothTruncationMultiplier B (e n)) :=
      (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)).add
        (Real.smoothTransition.continuous.comp ((continuous_id.neg.sub continuous_const).div_const _))
    exact (H.measurable.comp U).aestronglyMeasurable.mul I.aestronglyMeasurable
  have dom (n : ℕ) : ∀ᵐ x ∂μ,‖q n x‖≤|P x| := Eventually.of_forall (fun x=>by
    obtain ⟨⟨A,C⟩,_⟩ := actualOuter_same_smooth_truncation_multiplier_unit_bound_and_eventual_exact
      B (u x) (e n) B0 (e0 n)
    change ‖actualOuterSmoothTruncationMultiplier B (e n) (u x)*P x‖≤|P x|
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg A]
    exact (mul_le_mul_of_nonneg_right C (abs_nonneg _)).trans_eq (one_mul _))
  have pt : ∀ᵐ x ∂μ,Tendsto (fun n=>q n x) atTop (𝓝 (q₀ x)) := Eventually.of_forall (fun x=>by
    apply tendsto_const_nhds.congr'
    by_cases H : B < |u x|
    · have H₀ := eL.eventually (Iio_mem_nhds (sub_pos.mpr H))
      filter_upwards [H₀] with n N
      have O := (actualOuter_same_smooth_truncation_multiplier_unit_bound_and_eventual_exact
        B (u x) (e n) B0 (e0 n)).2 N.le
      change (if B < |u x| then P x else 0)=actualOuterSmoothTruncationMultiplier B (e n) (u x)*P x
      rw [ite_eq_left H,O,one_mul]
    · exact Eventually.of_forall (fun n=>by
        change (if B < |u x| then P x else 0)=actualOuterSmoothTruncationMultiplier B (e n) (u x)*P x
        rw [ite_eq_right H,actualOuter_same_smooth_truncation_multiplier_zero_of_bounded_height
          B (e n) (u x) (e0 n) (le_of_not_gt H),zero_mul]))
  have h := tendsto_integral_of_dominated_convergence (fun x=>|P x|) qm I.abs dom pt
  have z : (fun n=>∫ x,q n x ∂μ)=(fun _ : ℕ=>0) := funext zero
  rw [z] at h
  have eq := tendsto_nhds_unique h (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
  exact eq

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_smooth_test_null_flux_limits_to_original_sharp_test
