import C30RSeatEndsSheetAverage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Function Topology
open scoped ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

def physicalSmoothSheetGate (c δ x:ℝ):ℝ:=Real.smoothTransition (x/δ+c)

/-- A single genuine smooth nondecreasing cutoff in every width δ.
Its signed affine derivative at the actual section (r=0) is exactly
1/δ, not merely a difference across the zero section. -/
theorem one_smooth_stationary_sheet_cutoff_has_an_exact_positive_affine_derivative_on_the_original_zero_section :
    ∃c∈Ioo (0:ℝ) 1,∀δ>0,let h:=physicalSmoothSheetGate c δ
      ContDiff ℝ ∞ h ∧ Monotone h ∧
      (∀x,x≤ -δ→h x=0) ∧ (∀x,δ≤x→h x=1) ∧
      HasDerivAt h δ⁻¹ 0 ∧ Continuous (deriv h) ∧ (∀x,0≤deriv h x) ∧ 0<deriv h 0:=by
  have dif:Differentiable ℝ Real.smoothTransition:=(show ContDiff ℝ ∞ _ from Real.smoothTransition.contDiff).differentiable (by simp)
  obtain ⟨c,ci,der⟩:=exists_deriv_eq_slope Real.smoothTransition (a:=(0:ℝ)) (b:=1) zero_lt_one (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous.continuousOn dif.differentiableOn
  have one:deriv Real.smoothTransition c=1:=by simpa only [Real.smoothTransition.one_of_one_le le_rfl,Real.smoothTransition.zero_of_nonpos le_rfl,sub_zero,div_one] using der
  refine ⟨c,ci,?_⟩
  intro δ dp h
  have smooth:ContDiff ℝ ∞ h:=Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).add contDiff_const)
  have mon:Monotone h:=Real.smoothTransition.monotone.comp (fun x y xy=>by linarith only [div_le_div_of_nonneg_right xy dp.le])
  have base:HasDerivAt (fun x:ℝ=>x/δ+c) δ⁻¹ 0:=by simpa only [one_div] using ((hasDerivAt_id' (0:ℝ)).div_const δ).add_const c
  have hit:HasDerivAt h δ⁻¹ 0:=by
    have d:=(dif.differentiableAt (x:=c)).hasDerivAt
    rw [one] at d
    have val:(fun x:ℝ=>x/δ+c) 0=c:=by simp
    have dd:HasDerivAt Real.smoothTransition 1 ((fun x:ℝ=>x/δ+c) 0):=val.symm ▸ d
    change HasDerivAt (Real.smoothTransition ∘ (fun x:ℝ=>x/δ+c)) δ⁻¹ 0
    simpa only [one_mul] using (dd.comp 0 base)
  refine ⟨smooth,mon,?_,?_,hit,((smooth.of_le (by simp):ContDiff ℝ 1 h).continuous_deriv (by decide)),fun x=>mon.deriv_nonneg,?_⟩
  · intro x hx
    have m:x/δ≤ -1:=(div_le_iff₀ dp).mpr (by linarith only [hx])
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [m,ci.2])
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by have m:=div_le_div_of_nonneg_right hx dp.le;rw [div_self dp.ne'] at m;linarith [ci.1])
  · rw [hit.deriv];exact inv_pos.mpr dp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_smooth_stationary_sheet_cutoff_has_an_exact_positive_affine_derivative_on_the_original_zero_section
