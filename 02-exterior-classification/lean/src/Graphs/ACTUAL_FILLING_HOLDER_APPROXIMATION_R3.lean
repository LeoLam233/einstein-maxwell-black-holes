import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_UNIFORM_HOLDER_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! Smoothing true data for the closed inverse keeps the same
supremum and full Hölder price. The norm convergence asserted
here is uniform, not strong convergence in the Hölder norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Convolution
noncomputable section

theorem actualFilling_normalized_mollifier_preserves_same_Holder_price
    (k : ContDiffBump (0:SpaceModel)) (f : SpaceModel→ℝ) (α C : ℝ)
    (fC : Continuous f)
    (H : actualNewtonScalarHolderBound α C f) :
    actualNewtonScalarHolderBound α C (realMollification volume (k.normed volume) f) := by
  let K := k.normed (volume : Measure SpaceModel)
  let Q := realMollification volume K f
  have R (x : SpaceModel) : Q x=∫ z,K z*f (x-z) := by
    change realMollification volume K f x=_
    rw [realMollification_read]
    have E := (actualNewton_reflect_preserves_volume x).integral_comp
      (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding
      (fun z=>K z*f (x-z))
    change (∫ y,K (x-y)*f (x-(x-y)))=∫ z,K z*f (x-z) at E
    simpa only [sub_sub_cancel] using E
  have Kc : Continuous K := (k.contDiff_normed (n:=(0:ENat))).continuous
  have Ki : Integrable K volume := Kc.integrable_of_hasCompactSupport k.hasCompactSupport_normed
  have K1 : (∫ x,K x)=1 := k.integral_normed
  let A := fun x z=>K z*f (x-z)
  have AI (x : SpaceModel) : Integrable (A x) volume := by
    have C : Continuous (A x) := Kc.mul (fC.comp (continuous_const.sub continuous_id))
    have s : tsupport (A x)⊆tsupport K := tsupport_mul_subset_left
    exact C.integrable_of_hasCompactSupport (k.hasCompactSupport_normed.of_isClosed_subset (isClosed_tsupport _) s)
  change actualNewtonScalarHolderBound α C Q
  constructor
  · intro x
    rw [R]
    exact calc
      _ ≤ ∫ z,|A x z| := abs_integral_le_integral_abs
      _ ≤ ∫ z,C*K z := integral_mono (AI x).abs (Ki.const_mul C) (fun z=>by
        change |K z*f (x-z)|≤C*K z
        rw [abs_mul,abs_of_nonneg (k.nonneg_normed _),mul_comm (K z)]
        exact mul_le_mul_of_nonneg_right (H.1 _) (k.nonneg_normed _))
      _ = C := by rw [integral_const_mul,K1,mul_one]
  · intro x y
    rw [R,R,←integral_sub (AI x) (AI y)]
    exact calc
      _ ≤ ∫ z,|A x z-A y z| := abs_integral_le_integral_abs
      _ ≤ ∫ z,(C*‖x-y‖^α)*K z := integral_mono ((AI x).sub (AI y)).abs (Ki.const_mul _)
        (fun z=>by
          change |K z*f (x-z)-K z*f (y-z)|≤_
          rw [←mul_sub,abs_mul,abs_of_nonneg (k.nonneg_normed _),mul_comm (K z)]
          have H' := H.2 (x-z) (y-z)
          rw [sub_sub_sub_cancel_right] at H'
          exact mul_le_mul_of_nonneg_right H' (k.nonneg_normed _))
      _ = _ := by rw [integral_const_mul,K1,mul_one]

theorem actualFilling_same_Holder_data_smooth_approximation
    (f : SpaceModel→ℝ) (i : Integrable f volume) (α C : ℝ) (hα : 0<α) (C₀ : 0≤C)
    (H : actualNewtonScalarHolderBound α C f) :
    ∃ q : ℕ→SpaceModel→ℝ,(∀ n,ContDiff ℝ ∞ (q n)) ∧ TendstoUniformly q f atTop ∧
      ∀ n,actualNewtonScalarHolderBound α C (q n) := by
  let k := actualGraphShrinkingKernel
  let q := fun n=>realMollification volume ((k n).normed volume) f
  have fC := actualNewton_scalarHolder_continuous f α C hα H.2
  refine ⟨q,?_,actualGraph_shrinking_kernel_uniform_Holder f i α C hα C₀ H.2,?_⟩
  · intro n
    exact (k n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) i.locallyIntegrable (k n).contDiff_normed
  · intro n
    exact actualFilling_normalized_mollifier_preserves_same_Holder_price (k n) f α C fC H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_normalized_mollifier_preserves_same_Holder_price
#print axioms EMClassification.Tod4.actualFilling_same_Holder_data_smooth_approximation
