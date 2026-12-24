import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_RANK_ONE_METRIC_R6
import TOD4_HORIZONTAL_SHARP_ACTUAL_LAPSE_SCALE_R3

open Set Filter Function Matrix
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.StationaryTransform
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Exact pressure of the true stationary clock after the
prescribed rank transform, with the true adapted shift kept.
No vanishing of the stationary shift is used. The same formula
accepts the actual shift plus the differential of a graph. -/
theorem actualGraph_same_rank_family_comparison_clock_pressure_reads_true_adapted_shift
    (f ell D : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (θ : Ix3→ℝ) (f0 : f≠0) (D0 : D≠0)
    (Gγ : IsUnit γ.det) (Q : sharpQ ell f≠0) :
    let g : R4 := normRestStationaryCovariant f γ θ
    let T : V4 := frameUnit 0
    IsUnit g.det→g.transpose=g→
    let B := horizontalSharpMetric g T ell D;
    (-D)*(B⁻¹) 0 0 =
      ((sharpQ ell f)^2-(∑ i : Ix3,∑ j : Ix3,f^2*(γ⁻¹) i j*θ i*θ j))/f := by
  intro g T hg sym B
  have F : sharpNorm g T=f := by
    unfold sharpNorm
    change -frameTwoEval g (frameUnit 0) (frameUnit 0)=f
    rw [frameTwoEval_axes]
    change -(normRestStationaryCovariant f γ θ) 0 0=f
    rw [(actualS0_native_stationary_metric_time_and_mixed_rows f γ θ).1,neg_neg]
  have q : sharpQ ell (sharpNorm g T)≠0 := F.symm ▸ Q
  have inv := congrArg (fun A : R4=>A 0 0) (horizontalSharp_scaled_inverse g T ell D hg sym D0 q)
  rw [F] at inv
  have S : D*(B⁻¹) 0 0=(g⁻¹) 0 0+sharpC ell f := by
    simpa only [B,T,frameUnit,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
      rankTerm_slot,Pi.single_eq_same,mul_one] using inv
  have X := rest_actual_original_graph_stationary_inverse00 f γ θ f0 Gγ
  change (g⁻¹) 0 0= _ at X
  have h := sharpQc_identity ell f
  rw [X] at S
  apply (eq_div_iff f0).mpr
  field_simp [f0] at S
  linear_combination -S - h

/-- In the same comparison clock, the shift error is quadratic
in the three true tilted spatial slots, regardless of sign. -/
theorem actualGraph_rank_family_clock_defect_has_quadratic_same_shift_cost
    (f : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (θ : Ix3→ℝ)
    (G p : ℝ) (G0 : 0≤G) (p0 : 0≤p)
    (g : ∀ i j,|(γ⁻¹) i j|≤G) (h : ∀ i,|θ i|≤p) :
    |∑ i : Ix3,∑ j : Ix3,f^2*(γ⁻¹) i j*θ i*θ j|≤9*f^2*G*p^2 := by
  have row (i j : Ix3) : |f^2*(γ⁻¹) i j*θ i*θ j|≤f^2*G*p^2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg f)]
    calc
      _ ≤ f^2*G*p*p := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (g i j) (sq_nonneg f)) (h i)
          (abs_nonneg _) (mul_nonneg (sq_nonneg f) G0)) (h j)
        (abs_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg f) G0) p0)
      _ = _ := by ring
  calc
    _ ≤ ∑ i : Ix3,|∑ j : Ix3,f^2*(γ⁻¹) i j*θ i*θ j| := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ
        (fun i : Ix3=>∑ j : Ix3,f^2*(γ⁻¹) i j*θ i*θ j))
    _ ≤ ∑ i : Ix3,∑ j : Ix3,|f^2*(γ⁻¹) i j*θ i*θ j| := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j : Ix3=>f^2*(γ⁻¹) i j*θ i*θ j))
    _ ≤ ∑ _ : Ix3,∑ _ : Ix3,f^2*G*p^2 :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>row i j))
    _ = _ := by simp [Ix3]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_rank_family_comparison_clock_pressure_reads_true_adapted_shift
#print axioms EMClassification.Tod4.actualGraph_rank_family_clock_defect_has_quadratic_same_shift_cost
