import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Closed-filling collars keep the original radial differential.
The positive frozen-radius coefficient is equal to the original
radius at interpolation, and is constant on a genuine band at
the terminal sphere, so reflection there is smooth, not formal. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section

def actualFillingFrozenRadial (a b : ℝ) (x : ℝ) : ℝ :=
  a+Real.smoothTransition ((x-a)/(b-a))*(x-a)

theorem actualFilling_frozen_radial_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (actualFillingFrozenRadial a b) := by
  have s : ContDiff ℝ ∞ (fun x:ℝ=>(x-a)/(b-a)) := (contDiff_id.sub contDiff_const).div_const _
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp s).mul (contDiff_id.sub contDiff_const))

theorem actualFilling_frozen_radial_identity (a b x : ℝ) (ab : a<b) (bx : b≤x) :
    actualFillingFrozenRadial a b x=x := by
  have e : 1≤(x-a)/(b-a) := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith only [bx])
  unfold actualFillingFrozenRadial
  rw [Real.smoothTransition.one_of_one_le e,one_mul]
  ring

theorem actualFilling_frozen_radial_constant (a b x : ℝ) (ab : a<b) (xa : x≤a) :
    actualFillingFrozenRadial a b x=a := by
  have e : (x-a)/(b-a)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xa) (sub_pos.mpr ab).le
  unfold actualFillingFrozenRadial
  rw [Real.smoothTransition.zero_of_nonpos e,zero_mul,add_zero]

theorem actualFilling_frozen_radial_positive (a b x : ℝ) (a₀ : 0<a) (ab : a<b) :
    0<actualFillingFrozenRadial a b x := by
  by_cases h : x≤a
  · rwa [actualFilling_frozen_radial_constant a b x ab h]
  · exact add_pos_of_pos_of_nonneg a₀ (mul_nonneg
      (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))))

def actualFillingDoubledRadial (a b c : ℝ) (s : ℝ) : ℝ :=
  actualFillingFrozenRadial a b (c+|s|)

theorem actualFilling_doubled_radial_smooth_and_even
    (a b c : ℝ) (ca : c<a) (ab : a<b) :
    ContDiff ℝ ∞ (actualFillingDoubledRadial a b c) ∧
      (∀ s,actualFillingDoubledRadial a b c (-s)=actualFillingDoubledRadial a b c s) ∧
      (∀ s,b≤c+|s|→actualFillingDoubledRadial a b c s=c+|s|) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,fun s=>by simp only [actualFillingDoubledRadial,abs_neg],?_⟩
  · intro s
    by_cases e : s=0
    · subst s
      have G : actualFillingDoubledRadial a b c=ᶠ[𝓝 (0:ℝ)](fun _=>a) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(0:ℝ)|<a-c by simpa only [abs_zero] using sub_pos.mpr ca)] with z hz
        exact actualFilling_frozen_radial_constant a b _ ab (by linarith only [hz])
      exact contDiffAt_const.congr_of_eventuallyEq G
    · have H : ContDiffAt ℝ ∞ (fun x:ℝ=>|x|) s := by
        rcases lt_or_gt_of_ne e with h|h
        · have B : (fun x:ℝ=>|x|)=ᶠ[𝓝 s](fun x=>-x) := by
            filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h] with x hx
            exact abs_of_neg hx
          exact (contDiffAt_id.neg).congr_of_eventuallyEq B
        · have B : (fun x:ℝ=>|x|)=ᶠ[𝓝 s](fun x=>x) := by
            filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h] with x hx
            exact abs_of_pos hx
          exact contDiffAt_id.congr_of_eventuallyEq B
      exact (actualFilling_frozen_radial_smooth a b).contDiffAt.comp s (contDiffAt_const.add H)
  · intro s h
    exact actualFilling_frozen_radial_identity a b _ ab h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_frozen_radial_positive
#print axioms EMClassification.Tod4.actualFilling_doubled_radial_smooth_and_even
