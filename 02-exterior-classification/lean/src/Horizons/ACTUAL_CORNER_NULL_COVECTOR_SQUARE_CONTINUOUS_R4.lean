import NULL_AREA_GRADIENT_CONTDIFF_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

local notation "J" => SpaceTimeModel →L[ℝ] ℝ

/-- The physical inverse-metric read is jointly continuous in the original
chart point and the written covector. The gradient is literally the
existing original chart-gradient, evaluated on a linear test function. -/
theorem horizon_corner_actual_null_covector_square_continuous
    (G : Cov2) (z : SpaceTimeModel) (q : J)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) z)
    (hdet : (G z).det ≠ 0) :
    ContinuousAt (fun p : SpaceTimeModel × J =>
      p.2 (chartGradient G p.2 p.1)) (z,q) := by
  have hEval (p : SpaceTimeModel × J) :
      p.2 (chartGradient G p.2 p.1) =
        ∑ i : Ix4, ∑ j : Ix4, (G p.1)⁻¹ i j * p.2 (eAxis j) * p.2 (eAxis i) := by
    conv_lhs => rw [← sum_smul_eAxis (chartGradient G p.2 p.1)]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, (G p.1)⁻¹ i j * chartPartial p.2 p.1 j) * p.2 (eAxis i) = _
    rw [Finset.sum_mul]
    simp only [chartPartial, p.2.hasFDerivAt.fderiv]
  have hTerms (i j : Ix4) :
      ContDiffAt ℝ 1 (fun p : SpaceTimeModel × J =>
        (G p.1)⁻¹ i j * p.2 (eAxis j) * p.2 (eAxis i)) (z,q) := by
    have h₁ := (nullArea_chartMetric_inverse_contDiffAt G hG hdet i j).comp (z,q) contDiffAt_fst
    have h₂ (k : Ix4) : ContDiffAt ℝ 1 (fun p : SpaceTimeModel × J => p.2 (eAxis k)) (z,q) :=
      contDiffAt_snd.clm_apply contDiffAt_const
    exact (h₁.mul (h₂ j)).mul (h₂ i)
  have hS : ContDiffAt ℝ 1 (fun p : SpaceTimeModel × J =>
      ∑ i : Ix4, ∑ j : Ix4, (G p.1)⁻¹ i j * p.2 (eAxis j) * p.2 (eAxis i)) (z,q) :=
    ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => hTerms i j))
  rw [show (fun p : SpaceTimeModel × J => p.2 (chartGradient G p.2 p.1)) = _ from funext hEval]
  exact hS.continuousAt

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_null_covector_square_continuous
