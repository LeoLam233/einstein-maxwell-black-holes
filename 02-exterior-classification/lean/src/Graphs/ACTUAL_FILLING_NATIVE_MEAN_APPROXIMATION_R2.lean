import TOD4_GRAPH_ACTUAL_FILLING_MEAN_ZERO_PHYSICAL_TEST_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_APPROXIMATION_R3

/-! Mean-corrected smooth approximants preserve their full
Hölder modulus and converge uniformly to the same original
mean-zero forcing. Strong C^α convergence is not assumed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

theorem actualFilling_same_physical_mean_is_sup_contraction
    (μ : Measure B) [IsFiniteMeasure μ] (pos : 0<μ.real univ)
    (u : B→ᵇℝ) :
    |(∫ x,u x ∂μ)/μ.real univ|≤‖u‖ := by
  have uM := u.continuous.aestronglyMeasurable (μ:=μ)
  have I : Integrable (u:B→ℝ) μ :=
    (integrable_const ‖u‖).mono' uM (Eventually.of_forall u.norm_coe_le_norm)
  have J : |(∫ x,u x ∂μ)| ≤ μ.real univ*‖u‖ := by
    calc
      _ ≤ ∫ x,|u x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : B,‖u‖ ∂μ := integral_mono I.abs (integrable_const _) fun x=>by
        simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
      _ = _ := by rw [integral_const,smul_eq_mul]
  rw [abs_div,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  simpa only [mul_comm] using J

theorem actualFilling_smooth_approximate_load_same_mean_uniform_double_price
    [Nonempty B] (μ : Measure B) [IsFiniteMeasure μ] (pos : 0<μ.real univ)
    (f q : B→ᵇℝ) (f0 : (∫ x,f x ∂μ)=0)
    (d : ℝ) (near : ∀ x,|q x-f x|≤d) :
    ∀ x,|actualFillingSubtractPhysicalMean μ q x-f x|≤2*d := by
  let m := (∫ y,q y ∂μ)/μ.real univ
  let v : B→ᵇℝ := q-f
  have I (u : B→ᵇℝ) : Integrable (u:B→ℝ) μ :=
    (integrable_const ‖u‖).mono' u.continuous.aestronglyMeasurable
      (Eventually.of_forall u.norm_coe_le_norm)
  have mE : m=(∫ y,v y ∂μ)/μ.real univ := by
    unfold m
    change _=(∫ y,q y-f y ∂μ)/μ.real univ
    rw [integral_sub (I q) (I f),f0,sub_zero]
  have d₀ : 0≤d := (abs_nonneg _).trans (near (Classical.choice (inferInstance : Nonempty B)))
  have vB : ‖v‖≤d := (BoundedContinuousFunction.norm_le d₀).2
    (fun x=>by simpa only [v,Real.norm_eq_abs,BoundedContinuousFunction.sub_apply] using near x)
  have mB : |m|≤d := by
    rw [mE]
    exact (actualFilling_same_physical_mean_is_sup_contraction μ pos v).trans vB
  intro x
  change |q x-m-f x|≤2*d
  rw [show q x-m-f x=(q x-f x)-m by ring]
  exact (abs_sub _ _).trans (by linarith only [near x,mB])

omit [TopologicalSpace B] [BorelSpace B] in
theorem actualFilling_subtracting_true_physical_mean_keeps_written_Holder_seminorm
    (μ : Measure B) (q : B→ℝ) (e : SpaceModel→B) (x y : SpaceModel) :
    (actualFillingSubtractPhysicalMean μ q (e x))-(actualFillingSubtractPhysicalMean μ q (e y))=
      q (e x)-q (e y) := by
  unfold actualFillingSubtractPhysicalMean
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_physical_mean_is_sup_contraction
#print axioms EMClassification.Tod4.actualFilling_smooth_approximate_load_same_mean_uniform_double_price
#print axioms EMClassification.Tod4.actualFilling_subtracting_true_physical_mean_keeps_written_Holder_seminorm