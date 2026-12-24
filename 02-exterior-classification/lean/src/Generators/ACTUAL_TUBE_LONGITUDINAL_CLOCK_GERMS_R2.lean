import TOD6_HORIZON_GENERATOR_TUBE_LONGITUDINAL_LINEAR_PRICE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original longitudinal metric derivative is computed from
the two actual central clock germs: J=aK and g(∂r,∂s)=a. In
particular both occurrences of the derivative of a are the same. -/
theorem horizon_actual_tube_linear_longitudinal_from_same_clock_germs
    (G : Cov2) (Ψ : E → SpaceTimeModel) (x n s : E)
    (K : ℝ → SpaceTimeModel) (a : ℝ → ℝ) (da κ : ℝ) (dK : SpaceTimeModel)
    (hG : MetricJetAt G (Ψ x)) (hDet : (G (Ψ x)).det ≠ 0)
    (hSym : ∀ u v, chartB G (Ψ x) u v = chartB G (Ψ x) v u)
    (hΨ : ContDiffAt ℝ (1+1) Ψ x)
    (ha : HasDerivAt a da 0) (hK : HasDerivAt K dK 0)
    (hJ : (fun r : ℝ => fderiv ℝ Ψ (x+r • s) s) =ᶠ[𝓝 (0:ℝ)]
      (fun r => a r • K r))
    (hCross : (fun r : ℝ => immersionMetric G Ψ (x+r • s) n s) =ᶠ[𝓝 (0:ℝ)] a)
    (hPair : chartB G (Ψ x) (fderiv ℝ Ψ x n) (K 0) = 1)
    (hPar : dK + chartGamma G (Ψ x) (fderiv ℝ Ψ x s) (K 0) = κ • K 0) :
    immersionDM G Ψ x n s s = -2*(a 0)*κ := by
  let L := fun r : ℝ => x+r • s
  have hL : HasDerivAt L s 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const s).const_add x
  have hL0 : L 0 = x := by simp only [L,zero_smul,add_zero]
  have hDiff : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hDiffL := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hDiffJ : HasDerivAt (fun r : ℝ => fderiv ℝ Ψ (L r) s)
      (fderiv ℝ (fderiv ℝ Ψ) x s s) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using
      hDiffL.clm_apply (hasDerivAt_const (0:ℝ) s)
  have hJ' : fderiv ℝ (fderiv ℝ Ψ) x s s = da • K 0 + a 0 • dK := by
    simpa only [add_comm] using hDiffJ.unique ((ha.smul hK).congr_of_eventuallyEq hJ)
  have hVal : fderiv ℝ Ψ x s = a 0 • K 0 := by
    simpa only [zero_smul,add_zero] using hJ.self_of_nhds
  have hAcc : immersionA G Ψ x s = (da+a 0*κ) • K 0 := by
    unfold immersionA
    rw [chartGamma_geodesic,hJ',sub_neg_eq_add]
    rw [show chartGamma G (Ψ x) (fderiv ℝ Ψ x s) (fderiv ℝ Ψ x s) =
      a 0 • chartGamma G (Ψ x) (fderiv ℝ Ψ x s) (K 0) from
        (congrArg (chartGamma G (Ψ x) (fderiv ℝ Ψ x s)) hVal).trans (map_smul _ _ _)]
    rw [add_assoc,← smul_add,hPar,smul_smul,← add_smul]
  have hD := ((immersionMetric_diff (j:=Ψ) hG hΨ n s).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hL hL0.symm).unique (ha.congr_of_eventuallyEq hCross)
  exact horizon_generator_tube_linear_longitudinal_price G Ψ x n s (K 0) (a 0) da κ
    hG hDet hSym hΨ hPair hAcc hD

end
end EMClassification
#print axioms EMClassification.horizon_actual_tube_linear_longitudinal_from_same_clock_germs