import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The whole gradient on the same original height graph changes by
the original Hessian bound times the exact straight-segment length.
Only the actual positive gap segment needs to be regular. -/
theorem horizon_corner_same_height_gradient_price_along_written_segment
    (h : SpaceModel → ℝ) (x w : SpaceModel) (t : ℝ) (ht : 0 ≤ t)
    (C : NNReal)
    (hSmooth : ∀ s ∈ Icc (0:ℝ) t, ContDiffAt ℝ (1+1) h (x+s • w))
    (hH : ∀ s ∈ Icc (0:ℝ) t, ‖fderiv ℝ (fderiv ℝ h) (x+s • w)‖ ≤ C) :
    ‖fderiv ℝ h (x+t • w)-fderiv ℝ h x‖ ≤ (C:ℝ)*‖w‖*t := by
  let f : ℝ → SpaceModel →L[ℝ] ℝ := fun s => fderiv ℝ h (x+s • w)
  let d : ℝ → SpaceModel →L[ℝ] ℝ := fun s => fderiv ℝ (fderiv ℝ h) (x+s • w) w
  let K : NNReal := C * ‖w‖₊
  have hD (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : HasDerivAt f (d s) s := by
    have hX : HasDerivAt (fun u : ℝ => x+u • w) w s := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const w).const_add x)
    exact (((hSmooth s hs).fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hX)
  have hLip : LipschitzOnWith K f (Icc (0:ℝ) t) := by
    apply (convex_Icc (0:ℝ) t).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun s hs => (hD s hs).hasFDerivAt.hasFDerivWithinAt)
    intro s hs
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (d s)‖ ≤ (K:ℝ)
    have hB : ‖d s‖ ≤ (C:ℝ)*‖w‖ :=
      ((fderiv ℝ (fderiv ℝ h) (x+s • w)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hH s hs) (norm_nonneg _))
    simpa only [ContinuousLinearMap.norm_toSpanSingleton, K, NNReal.coe_mul, coe_nnnorm] using hB
  have h := hLip.dist_le_mul 0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht)
  rw [dist_eq_norm,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht,norm_sub_rev] at h
  simpa only [K, NNReal.coe_mul,coe_nnnorm,f,zero_smul,add_zero] using h

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_height_gradient_price_along_written_segment
