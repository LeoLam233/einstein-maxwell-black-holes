import STATIONARY_WRITTEN_CHART_CORE_R3
import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_PARAMETER_KERNEL_CINFTY_R5
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Smooth the genuinely measurable path value, not an assumed
smooth surrogate. The actual value is absorbed as the density of a
single fixed finite measure before differentiating the joint kernel. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem actualS1_temporal_same_rough_value_integral_has_smooth_kernel
    {X : Type} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Set X) (V K : Set Y) (Uo : IsOpen U) (Vo : IsOpen V) (Kc : IsCompact K) (KV : K⊆V)
    (μ : Measure Y) (μK : μ K<⊤)
    (v : Y→ℝ) (vm : Measurable v)
    (M : ℝ) (v0 : ∀ y,0≤v y) (vM : ∀ y,v y≤M)
    (J : X→Y→ℝ)
    (S : ContDiffOn ℝ ∞ (Function.uncurry J) (U×ˢV)) :
    ContDiffOn ℝ ∞ (fun x=>∫ y in K,v y*J x y ∂μ) U := by
  let h := fun y=>ENNReal.ofReal (v y)
  let ν := μ.withDensity h
  have hm : Measurable h := vm.ennreal_ofReal
  have B : ν K ≤ ENNReal.ofReal M * μ K := by
    rw [show ν K=(∫⁻ y in K,h y ∂μ) from withDensity_apply h Kc.measurableSet]
    calc
      _ ≤ ∫⁻ _ in K,ENNReal.ofReal M ∂μ :=
        lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (vM y))
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  have νK : ν K≠⊤ := ((lt_of_le_of_lt B (ENNReal.mul_lt_top ENNReal.ofReal_lt_top μK))).ne
  have SC : ContDiffOn ℝ ∞ (fun x=>∫ y in K,J x y ∂ν) U :=
    actualS1_temporal_compact_parameter_kernel_contDiffOn_infty U V K Uo Vo Kc KV ν
      (lt_top_iff_ne_top.mpr νK) J S
  have R (x : X) : (∫ y in K,J x y ∂ν)=(∫ y in K,v y*J x y ∂μ) := by
    rw [show ν=μ.withDensity h from rfl,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hm
        (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) (J x) Kc.measurableSet]
    simp only [h,ENNReal.toReal_ofReal (v0 _),smul_eq_mul]
  rw [show (fun x=>∫ y in K,v y*J x y ∂μ)=(fun x=>∫ y in K,J x y ∂ν) from
    funext (fun x=>(R x).symm)]
  exact SC

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_same_rough_value_integral_has_smooth_kernel
