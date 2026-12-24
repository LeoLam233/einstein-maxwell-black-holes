import TOD6_HORIZON_MOSER_RADIAL_CUTOFF_R2
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- The actual derivative budget of the smooth squared-distance cutoff
at all points, including the exterior where the derivative is zero. -/
theorem horizon_moser_radial_cutoff_fderiv_bound
    (x₀ : SpaceModel) {s t K : ℝ} (hs : 0 ≤ s) (hst : s < t) (hK : 0 ≤ K)
    (hQ : ∀ a : ℝ, |deriv Real.smoothTransition a| ≤ K) (x : SpaceModel) :
    ‖fderiv ℝ (horizonMoserRadialCutoff x₀ s t) x‖ ≤ 2*K/(t-s) := by
  let η := horizonMoserRadialCutoff x₀ s t
  let q := fun y : SpaceModel => (t^2-s^2)⁻¹ • (‖y-x₀‖^2-s^2)
  have hD : 0 < t^2-s^2 := by nlinarith only [hs,hst,mul_pos (sub_pos.mpr hst) (show 0 < t+s by linarith)]
  by_cases hx : x ∈ closedBall x₀ t
  · have hx' : ‖x-x₀‖ ≤ t := by simpa only [mem_closedBall,dist_eq_norm] using hx
    have hId : HasFDerivAt (fun y : SpaceModel => y-x₀) (ContinuousLinearMap.id ℝ SpaceModel) x :=
      (ContinuousLinearMap.id ℝ SpaceModel).hasFDerivAt.sub_const x₀
    have hSq := (hasStrictFDerivAt_norm_sq (x-x₀)).hasFDerivAt.comp x hId
    have hDer := (hSq.sub_const (s^2)).const_smul (t^2-s^2)⁻¹
    have hT := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by decide) (q x)).hasDerivAt
    have hη := (hT.comp_hasFDerivAt x hDer).const_sub 1
    have hDef : η = fun a => 1-Real.smoothTransition (q a) := by
      funext a
      unfold η horizonMoserRadialCutoff q
      rw [smul_eq_mul,div_eq_mul_inv,mul_comm (‖a-x₀‖^2-s^2)]
    change ‖fderiv ℝ η x‖ ≤ _
    rw [hDef]
    change ‖fderiv ℝ (fun a => 1-(Real.smoothTransition ∘ q) a) x‖ ≤ _
    rw [hη.fderiv]
    have hInner : ‖innerSL ℝ (x-x₀)‖ ≤ ‖x-x₀‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      rw [innerSL_apply_apply,Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    have hB : ‖(2:ℕ) • innerSL ℝ (x-x₀)‖ ≤ 2*t := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul]
      norm_num only [Nat.cast_ofNat,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
      exact mul_le_mul_of_nonneg_left (hInner.trans hx') (show 0 ≤ (2:ℝ) by norm_num)
    simp only [ContinuousLinearMap.comp_id,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_nonneg hD.le]
    calc
      _ ≤ K*((t^2-s^2)⁻¹*(2*t)) :=
        mul_le_mul (hQ _) (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hD.le))
          (by positivity) hK
      _ ≤ 2*K/(t-s) := by
        have hI : (t^2-s^2)⁻¹*(2*t) ≤ 2/(t-s) := by
          rw [mul_comm ((t^2-s^2)⁻¹),← div_eq_mul_inv,div_le_div_iff₀ hD (sub_pos.mpr hst)]
          nlinarith only [mul_nonneg hs (sub_nonneg.mpr hst.le)]
        exact (mul_le_mul_of_nonneg_left hI hK).trans_eq (by ring)
  · have hZ : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx ((horizonMoserRadialCutoff_props x₀ hs hst).2.2.1 h))
    rw [hZ.fderiv_eq]
    simp only [Pi.zero_def,fderiv_const_apply,norm_zero]
    positivity

end
end EMClassification
#print axioms EMClassification.horizon_moser_radial_cutoff_fderiv_bound