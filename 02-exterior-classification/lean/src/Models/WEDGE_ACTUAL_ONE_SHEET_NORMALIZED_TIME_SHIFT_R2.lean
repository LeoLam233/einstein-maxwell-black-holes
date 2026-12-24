import TOD2_WEDGE_ACTUAL_STATIONARY_TEMPORAL_AVERAGE_DERIVATIVE_R3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! C30R L2018–L2035. The true whole-line renormalized stationary
average changes by exactly t on the same physical affine generator
flow. The one-sided constant tails cancel; no integral of H alone
over the whole line is used. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_renormalized_whole_real_average_translation
    (f ζ:ℝ→ℝ) (F:Continuous f) (Z:Continuous ζ) (C:ℝ) (c:0≤C)
    (lo:∀ s≤ -C,f s=0) (hi:∀ s≥C,f s=1)
    (zlo:∀ s≤ -C,ζ s=0) (zhi:∀ s≥C,ζ s=1)
    (t:ℝ) :
    (∫ s:ℝ,f (s+t)-ζ s) = (∫ s:ℝ,f s-ζ s)+t := by
  let R := |t|+C+1
  have tL := neg_abs_le t
  have tU := le_abs_self t
  have R0 : 0<R := by dsimp [R]; positivity
  have C1 : C≤R := by dsimp [R]; linarith [abs_nonneg t]
  have M (u:ℝ) (hu:|u|≤|t|) :
      (∫ s:ℝ,f (s+u)-ζ s)=(∫ s in -R..R,f (s+u)-ζ s) := by
    rw [intervalIntegral.integral_of_le (by linarith only [R0]),←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases h:s∈Ioc (-R) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have huL : -|t|≤u := (abs_le.mp hu).1
      have huU : u≤|t| := (abs_le.mp hu).2
      have caseS : s≤ -R∨R<s := by
        by_contra! K
        exact h ⟨K.1,K.2⟩
      rcases caseS with l|h
      · have lf : s+u≤ -C := by dsimp [R] at l; linarith only [l,huU]
        rw [lo _ lf,zlo _ (by linarith only [l,C1]),sub_zero]
      · have hf : C≤s+u := by dsimp [R] at h; linarith only [h,huL]
        rw [hi _ hf,zhi _ (C1.trans h.le),sub_self]
  rw [M t le_rfl]
  have M0 := M 0 (by simp)
  simp only [add_zero] at M0
  rw [M0]
  have DF : Continuous (fun s:ℝ=>f (s+t)) := F.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (DF.intervalIntegrable _ _) (Z.intervalIntegrable _ _),
    intervalIntegral.integral_sub (F.intervalIntegrable _ _) (Z.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_add_right]
  let primitive := fun b:ℝ=>∫ s in 0..b,f s
  have P (a b:ℝ) : (∫ s in a..b,f s)=primitive b-primitive a := by
    have K := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (F.intervalIntegrable 0 a) (F.intervalIntegrable a b)
    change primitive a+(∫ s in a..b,f s)=primitive b at K
    linarith only [K]
  have L0 : (∫ s in -R..(-R+t),f s)=0 := by
    have L (s:ℝ) (hs:s∈uIcc (-R) (-R+t)) : f s=(0:ℝ) := by
      have H : s≤max (-R) (-R+t) := hs.2
      apply lo
      have H' : max (-R) (-R+t)≤ -C := by
        apply max_le <;> dsimp [R] <;> linarith
      exact H.trans H'
    rw [intervalIntegral.integral_congr L,intervalIntegral.integral_const]
    simp
  have H1 : (∫ s in R..(R+t),f s)=t := by
    have L (s:ℝ) (hs:s∈uIcc R (R+t)) : f s=(1:ℝ) := by
      have H : min R (R+t)≤s := hs.1
      apply hi
      have H' : C≤min R (R+t) := by
        apply le_min <;> dsimp [R] <;> linarith
      exact H'.trans H
    rw [intervalIntegral.integral_congr L,intervalIntegral.integral_const]
    simp
  rw [P] at L0 H1
  rw [P (-R+t) (R+t),P (-R) R]
  linarith only [L0,H1]

theorem original_one_sheet_whole_average_true_stationary_shift
    {D:Type*} (action:StationaryFlow D) (H:D→ℝ) (ζ:ℝ→ℝ) (p:D)
    (h:Continuous (fun s:ℝ=>H (action.eval s p))) (z:Continuous ζ)
    (C:ℝ) (c:0≤C) (lo:∀ s≤ -C,H (action.eval s p)=0)
    (hi:∀ s≥C,H (action.eval s p)=1)
    (zlo:∀ s≤ -C,ζ s=0) (zhi:∀ s≥C,ζ s=1) (t:ℝ) :
    (∫ s:ℝ,H (action.eval s (action.eval t p))-ζ s)=
      (∫ s:ℝ,H (action.eval s p)-ζ s)+t := by
  have E : (fun s:ℝ=>H (action.eval s (action.eval t p))-ζ s)=
      (fun s:ℝ=>H (action.eval (s+t) p)-ζ s) := by
    funext s
    rw [action.add]
  rw [E]
  exact original_renormalized_whole_real_average_translation
    (fun s=>H (action.eval s p)) ζ h z C c lo hi zlo zhi t

end
end EMClassification
#print axioms EMClassification.original_renormalized_whole_real_average_translation
#print axioms EMClassification.original_one_sheet_whole_average_true_stationary_shift
