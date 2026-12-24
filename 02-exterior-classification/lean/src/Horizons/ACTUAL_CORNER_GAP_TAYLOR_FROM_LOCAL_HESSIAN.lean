import TOD2_WEDGE_TAYLOR_R3
import TOD2_WEDGE_TRUE_GAP_PRICE_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The paper's gap Taylor estimate comes from the actual
difference Hessian price on the unmodified positive region.
The physical length of the short segment, not its arbitrary
unit-interval parameter, controls the remainder. -/
theorem horizon_actual_corner_gap_taylor_from_local_hessian
    (d : SpaceModel → ℝ) (x w : SpaceModel) (C t : ℝ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (h0 : 0 < d x)
    (B : Set SpaceModel) (hSmooth : ∀ y ∈ B, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ B, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖))
    (hShort : 2*(1+C)*(t*‖w‖) ≤ 1)
    (hBox : ∀ s ∈ Icc (0:ℝ) t, x+s • w ∈ B)
    (hIn : ∀ s ∈ Icc (0:ℝ) t, 0 < d (x+s • w)) :
    |d (x+t • w)-d x-t*fderiv ℝ d x w| ≤
      2*C*(d x+‖fderiv ℝ d x‖)*‖w‖^2*t^2 := by
  by_cases hw : w = 0
  · subst w
    simp
  let a := ‖w‖
  let v := a⁻¹ • w
  let L := t*a
  let q := fun s : ℝ => x+s • v
  have ha : 0 < a := norm_pos_iff.mpr hw
  have hv : ‖v‖ = 1 := by
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  have hL : 0 ≤ L := mul_nonneg ht ha.le
  have hq (s : ℝ) : q s = x+(s/a) • w := by simp only [q,v,smul_smul,div_eq_mul_inv]
  have hSeg (s : ℝ) (hs : s ∈ Icc 0 L) : q s ∈ B := by
    rw [hq]
    exact hBox (s/a) ⟨div_nonneg hs.1 ha.le,(div_le_iff₀ ha).mpr hs.2⟩
  have hP (s : ℝ) (hs : s ∈ Icc 0 L) : 0 < d (q s) := by
    rw [hq]
    exact hIn (s/a) ⟨div_nonneg hs.1 ha.le,(div_le_iff₀ ha).mpr hs.2⟩
  have hqd (s : ℝ) : HasDerivAt q v s := by
    simpa only [q,id_eq,one_smul] using (((hasDerivAt_id s).smul_const v).const_add x)
  let e : (SpaceModel →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p v‖ ≤ 1 * ‖p‖
    simpa only [hv,mul_one,one_mul] using p.le_opNorm v
  let F := fun s : ℝ => fderiv ℝ (fderiv ℝ d) (q s) v
  have hCq : Continuous q := continuous_iff_continuousAt.mpr fun s => (hqd s).continuousAt
  have hD₁ (s : ℝ) (hs : s ∈ Icc 0 L) : ContDiffAt ℝ 1 (fderiv ℝ d) (q s) :=
    (hSmooth _ (hSeg s hs) (hP s hs)).fderiv_right_succ
  have hD₂ (s : ℝ) (hs : s ∈ Icc 0 L) : ContinuousAt (fderiv ℝ (fderiv ℝ d)) (q s) := by
    have hS : ContDiffAt ℝ (0+1) (fderiv ℝ d) (q s) := hD₁ s hs
    exact hS.fderiv_right_succ.continuousAt
  have hF : ContinuousOn F (Icc 0 L) := fun s hs =>
    (((hD₂ s hs).comp (hCq.continuousAt)).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨_,hT⟩ := original_wedge_taylor_short_segment (d ∘ q) (fderiv ℝ d ∘ q) F e C L
    hC hL hShort he
    (fun s hs => ((hSmooth _ (hSeg s hs) (hP s hs)).continuousAt.comp (hCq.continuousAt)).continuousWithinAt)
    (fun s hs => ((hD₁ s hs).continuousAt.comp (hCq.continuousAt)).continuousWithinAt) hF
    (fun s hs => ((hSmooth _ (hSeg s (Ioo_subset_Icc_self hs)) (hP s (Ioo_subset_Icc_self hs))).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hqd s))
    (fun s hs => ((hD₁ s (Ioo_subset_Icc_self hs)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hqd s))
    (fun s hs => by
      have hA := (fderiv ℝ (fderiv ℝ d) (q s)).le_opNorm v
      simpa only [F,Function.comp_apply,Real.norm_eq_abs,hv,mul_one,abs_of_pos (hP s hs)] using hA.trans
        (mul_le_mul_of_nonneg_right (hH _ (hSeg s hs) (hP s hs)) (norm_nonneg v))) L ⟨hL,le_rfl⟩
  have hq0 : q 0 = x := by simp [q]
  have hqL : q L = x+t • w := by rw [hq]; dsimp only [L]; rw [mul_div_cancel_right₀ _ ha.ne']
  have hLin : L * e (fderiv ℝ d x) = t * fderiv ℝ d x w := by
    change (t*a) * fderiv ℝ d x (a⁻¹ • w) = _
    rw [map_smul,smul_eq_mul,← mul_assoc, mul_assoc t a, mul_inv_cancel₀ ha.ne',mul_one]
  simpa only [Function.comp_def,hq0,hqL,hLin,abs_of_pos h0,L,a,mul_pow,mul_comm (t^2),mul_assoc] using hT

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_gap_taylor_from_local_hessian
