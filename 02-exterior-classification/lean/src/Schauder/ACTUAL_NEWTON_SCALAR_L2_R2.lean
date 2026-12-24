import TOD4_SCHAUDER_ACTUAL_NEWTON_MASS
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_TEST_AE_READ

/-! Strong scalar source convergence for the same fixed-support
canonical Newton regularization, with an explicit dominating
constant times the single closed ball containing both supports. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualNewton_fixed_support_source_strong_L2
    (f : SpaceModel→ℝ) (fc : Continuous f) (α C S : ℝ)
    (hα : 0<α) (hC : 0≤C)
    (su : tsupport f⊆closedBall (0:SpaceModel) S)
    (price : ∀ x,|f x|≤C) (hold : ∀ x y,|f x-f y|≤C*‖x-y‖^α)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (hr₁ : ∀ n,r n≤1) (r₀ : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualNewtonSmoothDatum f (r n) x-f x)^2) atTop (𝓝 0) := by
  let B := closedBall (0:SpaceModel) (S+1)
  let g := fun n=>actualNewtonSmoothDatum f (r n)
  let v := fun n x=>(g n x-f x)^2
  let U := B.indicator (fun _ : SpaceModel=>4*C^2)
  have pack (n : ℕ) := actualNewton_mollifier_true_datum_bounds f fc (r n) S C (hr n) su price
  have supp (n : ℕ) : tsupport (g n)⊆B :=
    (pack n).2.2.1.trans (closedBall_subset_closedBall (by linarith only [hr₁ n]))
  have fB : tsupport f⊆B := su.trans (closedBall_subset_closedBall (by linarith))
  have intU : Integrable U volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have mv (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    (((pack n).1.continuous.sub fc).pow 2).aestronglyMeasurable
  have d (n : ℕ) (x : SpaceModel) : ‖v n x‖≤U x := by
    by_cases hx : x∈B
    · change ‖(g n x-f x)^2‖≤B.indicator (fun _ : SpaceModel=>4*C^2) x
      rw [indicator_of_mem hx,Real.norm_of_nonneg (sq_nonneg _)]
      have H := (abs_sub (g n x) (f x)).trans (add_le_add ((pack n).2.2.2 x) (price x))
      have K := (sq_le_sq₀ (abs_nonneg _) (add_nonneg hC hC)).2 H
      rw [sq_abs] at K
      exact K.trans_eq (by ring)
    · have H : g n x=0 := image_eq_zero_of_notMem_tsupport (fun q=>hx (supp n q))
      have K : f x=0 := image_eq_zero_of_notMem_tsupport (fun q=>hx (fB q))
      simp only [v,H,K,sub_zero,zero_pow (by decide : (2:ℕ)≠0),norm_zero,U,indicator_of_notMem hx,le_rfl]
  have b₀ : Tendsto (fun n=>(C*(r n)^α)^2) atTop (𝓝 0) := by
    have c : ContinuousAt (fun y : ℝ=>y^α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
    simpa only [Function.comp_apply,Real.zero_rpow hα.ne',mul_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      (((c.tendsto.comp r₀).const_mul C).pow 2)
  have p (x : SpaceModel) : Tendsto (fun n=>v n x) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>sq_nonneg _) _ b₀
    intro n
    have K := actualNewton_mollifier_uniform_approximation f fc α C (r n) (hr n).le hα.le hC hold x
    have hC' : 0≤C*(r n)^α := mul_nonneg hC (Real.rpow_nonneg (hr n).le _)
    simpa only [v,g,sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC').2 K
  have L := tendsto_integral_of_dominated_convergence U mv intU
    (fun n=>Eventually.of_forall (d n)) (Eventually.of_forall p)
  simpa only [v,g,integral_zero] using L

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_fixed_support_source_strong_L2
