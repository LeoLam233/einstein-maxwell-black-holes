import TOD6_HORIZON_ACTUAL_SOBOLEV_LIPSCHITZ_R3
import TOD6_HORIZON_MOSER_REAL_NORM_READ_R2
import TOD6_HORIZON_COMPACT_LIPSCHITZ_FDERIV_MEMLP_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- Turn one real cutoff energy into the actual nested-ball moment
gain. The same W and cutoff are used before and after Sobolev. -/
theorem horizon_moser_actual_nested_ball_step :
    ∃ S : NNReal, ∀ (W η : SpaceModel → ℝ) (n : ℕ) (_hn : 0 < n)
      (C : NNReal) (s t E : ℝ), 0 ≤ E →
      let U := fun x => η x*W x^n
      let p := (2:ℝ)*(n:ℝ)
      LipschitzWith C U → HasCompactSupport U →
      (∀ x, t < ‖x‖ → U x = 0) →
      (∀ x ∈ closedBall (0 : SpaceModel) s, η x = 1) →
      (∫ x, ‖fderiv ℝ U x‖^2) ≤ E*(∫ x in closedBall (0:SpaceModel) t, W x^(2*n)) →
      (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
        (((S:ℝ)^2)*E) ^ p⁻¹ * (∫ x in closedBall (0:SpaceModel) t, W x^(2*n)) ^ p⁻¹ := by
  obtain ⟨S,hSob⟩ := horizon_actual_sobolev_three_lipschitz
  refine ⟨S,?_⟩
  intro W η n hn C s t E hE U p hLip hK hOutside hOne hEnergy
  have hp : 0 < p := by dsimp [p]; positivity
  let X := ∫ x, U x^6
  let Y := ∫ x, ‖fderiv ℝ U x‖^2
  let Z := ∫ x in closedBall (0:SpaceModel) t, W x^(2*n)
  let Xs := ∫ x in closedBall (0:SpaceModel) s, W x^(6*n)
  have hU6 (x : SpaceModel) : 0 ≤ U x^6 := Even.pow_nonneg (by decide : Even (6:ℕ)) _
  have hXs (x : SpaceModel) : 0 ≤ W x^(6*n) := by
    rw [pow_mul]
    exact pow_nonneg (Even.pow_nonneg (by decide : Even (6:ℕ)) _) _
  have hZ (x : SpaceModel) : 0 ≤ W x^(2*n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ht : 0 ≤ t ∨ U = 0 := by
    by_cases h : 0 ≤ t
    · exact Or.inl h
    · exact Or.inr (funext (fun x => hOutside x ((lt_of_not_ge h).trans_le (norm_nonneg _))))
  have hSobU : eLpNorm U 6 volume ≤ (S:ℝ≥0∞)*eLpNorm (fderiv ℝ U) 2 volume := by
    rcases ht with ht | hU₀
    · exact hSob U C hLip t ht hOutside
    · rw [hU₀]
      simp
  have hD := horizon_compact_lipschitz_fderiv_memLp U hLip hK 2
  have hS := horizon_sobolev_eLp_to_same_integral_moments volume U (fderiv ℝ U) S
    hLip.continuous.aestronglyMeasurable hD hSobU
  have hP := horizon_moser_sobolev_norm_step (X:=X) (Y:=Y) (Z:=Z)
    (integral_nonneg hU6) (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg hZ) hE hp hS hEnergy
  have hU6K : HasCompactSupport (fun x => U x^6) :=
    hK.of_isClosed_subset isClosed_closure (closure_mono (fun x hx h => hx (by change U x^6 = 0; rw [h]; norm_num)))
  have hUI : Integrable (fun x => U x^6) (volume : Measure SpaceModel) :=
    (hLip.continuous.pow 6).integrable_of_hasCompactSupport hU6K
  have hXsEq : Xs = ∫ x in closedBall (0:SpaceModel) s, U x^6 := by
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro x hx
    change W x^(6*n) = (η x* W x^n)^6
    rw [hOne x hx,one_mul,Nat.mul_comm 6 n,pow_mul]
  have hSX : Xs ≤ X := by
    rw [hXsEq]
    exact setIntegral_le_integral hUI (Eventually.of_forall hU6)
  exact (Real.rpow_le_rpow (integral_nonneg hXs) hSX
    (inv_nonneg.mpr (mul_nonneg (by norm_num) hp.le))).trans hP

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_nested_ball_step