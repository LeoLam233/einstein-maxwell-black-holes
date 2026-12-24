import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BILINEAR_PRODUCT_R5
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BUNDLE_R5
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact scalar secants underlying the genuine Hölder implicit
map. Their two-point slope is controlled by the derivative of
the same scalar nonlinearity (used for positive inverse roots). -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BigOperators
noncomputable section

def actualFillingSecant (g : ℝ→ℝ) (a b : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,g (b+t*(a-b))

theorem actualFilling_secant_recovers_value_difference
    (F g : ℝ→ℝ) (D : ∀ x,HasDerivAt F (g x) x)
    (C : Continuous g) (a b : ℝ) :
    F a-F b=(a-b)*actualFillingSecant g a b := by
  let X := fun t : ℝ=>b+t*(a-b)
  have A (t : ℝ) : HasDerivAt X (a-b) t := by
    simpa only [X,id_eq,one_mul] using ((hasDerivAt_id' t).mul_const (a-b)).const_add b
  have H (t : ℝ) (_ : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (F∘X) ((a-b)*g (X t)) t := by
    simpa only [mul_comm] using (D (X t)).comp t (A t)
  have C' : Continuous (fun t=>(a-b)*g (X t)) :=
    continuous_const.mul (C.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt H (C'.intervalIntegrable 0 1)
  rw [Function.comp_apply,Function.comp_apply,intervalIntegral.integral_const_mul] at E
  simpa only [actualFillingSecant,X,Function.comp_apply,one_mul,zero_mul,add_zero,
    show b+(a-b)=a by ring] using E.symm

theorem actualFilling_secant_uniform_abs
    (g : ℝ→ℝ) (M : ℝ) (B : ∀ x,|g x|≤M) (a b : ℝ) :
    |actualFillingSecant g a b|≤M := by
  let h := fun t : ℝ=>g (b+t*(a-b))
  have D : ∀ t∈uIcc (0:ℝ) 1,‖h t‖≤M := fun t _=>by
    rw [Real.norm_eq_abs]
    exact B _
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht=>D t (uIoc_subset_uIcc ht))
  change ‖(∫ t in (0:ℝ)..1,h t)‖≤_ at r
  simpa only [actualFillingSecant,h,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    r

theorem actualFilling_secant_two_value_Lipschitz
    (g : ℝ→ℝ) (C : Continuous g) (L : ℝ) (L₀ : 0≤L)
    (B : ∀ x y,|g x-g y|≤L*|x-y|) (a b c d : ℝ) :
    |actualFillingSecant g a b-actualFillingSecant g c d|≤L*(|a-c|+|b-d|) := by
  let X := fun t : ℝ=>b+t*(a-b)
  let Y := fun t : ℝ=>d+t*(c-d)
  have xc : Continuous (g∘X) := C.comp (continuous_const.add (continuous_id.mul continuous_const))
  have yc : Continuous (g∘Y) := C.comp (continuous_const.add (continuous_id.mul continuous_const))
  unfold actualFillingSecant
  change |(∫ t in (0:ℝ)..1,(g∘X) t)-(∫ t in (0:ℝ)..1,(g∘Y) t)|≤_
  rw [←intervalIntegral.integral_sub (xc.intervalIntegrable 0 1) (yc.intervalIntegrable 0 1)]
  have Z (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : ‖(g∘X) t-(g∘Y) t‖≤L*(|a-c|+|b-d|) := by
    have e : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have p : |X t-Y t|≤|a-c|+|b-d| := by
      have h : X t-Y t=t*(a-c)+(1-t)*(b-d) := by dsimp [X,Y]; ring
      rw [h]
      calc
        _ ≤ |t*(a-c)|+|(1-t)*(b-d)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul,abs_mul,abs_of_nonneg e.1,abs_of_nonneg (sub_nonneg.mpr e.2)]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) e.2)
            (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [e.1]))
    rw [Real.norm_eq_abs]
    exact (B _ _).trans (mul_le_mul_of_nonneg_left p L₀)
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht=>Z t (uIoc_subset_uIcc ht)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_secant_recovers_value_difference
#print axioms EMClassification.Tod4.actualFilling_secant_uniform_abs
#print axioms EMClassification.Tod4.actualFilling_secant_two_value_Lipschitz
