import TOD6_OTHER_END_ACTUAL_COALESCING_ESCAPE_WEIGHT
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set
namespace EMClassification
noncomputable section

/-- This comparison is the same translated r^(-1-α) integral budget,
written with its exact primitive so it also covers every finite prefix. -/
theorem other_end_actual_escape_log_gap_uniform_budget
    (R α C T : ℝ) (hR : 0 < R) (hα : 0 < α) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (f : ℝ → ℝ)
    (hF : ∀ s ∈ Icc (0:ℝ) T, ∃ d, HasDerivAt f d s ∧
      |d| ≤ C*(R^2+s^2/2)^(-(1+α)/2)) :
    |f T-f 0| ≤ (C*2^(1+α))*(R^(-α)/α) := by
  let W := C*2^(1+α)
  let g := fun s : ℝ => W*((R^(-α)-(R+s)^(-α))/α)
  have hG (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      HasDerivAt g (W*(R+s)^(-(1+α))) s := by
    have hp : 0 < R+s := add_pos_of_pos_of_nonneg hR hs.1
    have hS : HasDerivAt (fun t : ℝ => R+t) 1 s := (hasDerivAt_id s).const_add R
    have hA := hS.rpow_const (p:= -α) (Or.inl hp.ne')
    have hB := (((hasDerivAt_const s (R^(-α))).sub hA).div_const α).const_mul W
    convert hB using 1
    rw [show -α-1 = -(1+α) by ring]
    field_simp [hα.ne']
    ring
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      ∃ d, HasDerivAt f d s ∧ |d| ≤ W*(R+s)^(-(1+α)) := by
    obtain ⟨d,hd,hde⟩ := hF s hs
    refine ⟨d,hd,hde.trans ?_⟩
    simpa only [W,mul_assoc] using mul_le_mul_of_nonneg_left
      (other_end_actual_corner_escape_radial_power_bound R s α hR hs.1 hα) hC
  have hGc : ContinuousOn g (Icc (0:ℝ) T) :=
    fun s hs => (hG s hs).continuousAt.continuousWithinAt
  have hFc : ContinuousOn f (Icc (0:ℝ) T) := by
    intro s hs
    obtain ⟨_,hd,_⟩ := hF s hs
    exact hd.continuousAt.continuousWithinAt
  have hP : MonotoneOn (fun s => g s + f s) (Icc (0:ℝ) T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hGc.add hFc)
    · intro s hs
      have hs' := interior_subset hs
      obtain ⟨_,h,_⟩ := hd s hs'
      exact ((hG s hs').add h).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' := interior_subset hs
    obtain ⟨d,hd,hA⟩ := hd s hs'
    rw [((hG s hs').add hd).deriv]
    linarith [(abs_le.mp hA).1]
  have hN : MonotoneOn (fun s => g s - f s) (Icc (0:ℝ) T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hGc.sub hFc)
    · intro s hs
      have hs' := interior_subset hs
      obtain ⟨_,h,_⟩ := hd s hs'
      exact ((hG s hs').sub h).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' := interior_subset hs
    obtain ⟨d,hd,hA⟩ := hd s hs'
    rw [((hG s hs').sub hd).deriv]
    linarith [(abs_le.mp hA).2]
  have hZ : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,hT⟩
  have hE : T ∈ Icc (0:ℝ) T := ⟨hT,le_rfl⟩
  have hgZ : g 0 = 0 := by simp [g]
  have hAbs : |f T-f 0| ≤ g T := by
    apply abs_le.mpr
    have hp := hP hZ hE hT
    have hn := hN hZ hE hT
    simp only [hgZ,zero_add,zero_sub] at hp hn
    exact ⟨by linarith,by linarith⟩
  refine hAbs.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)))
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (add_nonneg hR.le hT) _)) hα.le

end
end EMClassification
#print axioms EMClassification.other_end_actual_escape_log_gap_uniform_budget