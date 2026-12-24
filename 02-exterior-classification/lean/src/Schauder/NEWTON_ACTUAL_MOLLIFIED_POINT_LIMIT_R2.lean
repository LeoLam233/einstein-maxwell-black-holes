import TOD4_SCHAUDER_NEWTON_ACTUAL_TWO_SCALE_ERROR_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_HOLDER_MOLLIFIER_R2

/-! At a fixed actual Newton observation point the uniformly
Hölder compact data can be mollified before taking the
compensated singular integral. We use the independently
controlled inner and outer cuts, not a circular compactness
assumption about the unknown Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualNewton_compensated_mollified_tendsto_same
    (u : SpaceModel→ℝ) (hu : Continuous u) (α C B S : ℝ)
    (hα : 0<α) (hC : 0≤C) (hB : 0≤B) (hU : ∀ x,|u x|≤B)
    (hH : ∀ x y,|u x-u y|≤C*‖x-y‖^α)
    (hS : tsupport u⊆closedBall (0:SpaceModel) S)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (hr₁ : ∀ n,r n≤1) (r₀ : Tendsto r atTop (𝓝 0))
    (x : SpaceModel) (i j : Ix3) :
    Tendsto (fun n=>actualNewtonCompensatedHessian (actualNewtonSmoothDatum u (r n)) x i j)
      atTop (𝓝 (actualNewtonCompensatedHessian u x i j)) := by
  let U := fun n=>actualNewtonSmoothDatum u (r n)
  let E := fun n=>C*(r n)^α
  let R := 2+‖x‖+max (S+1) 0
  let M := fun a=>4*(2*C)*((2*a)^α/α)
  have RM : ‖x‖+(S+1)≤R := by dsimp only [R]; linarith only [le_max_left (S+1) 0]
  have R₁ : 1≤R := by dsimp only [R]; linarith only [norm_nonneg x,le_max_right (S+1) 0]
  have UQ (n : ℕ) := actualNewton_mollifier_true_datum_bounds u hu (r n) S B (hr n) hS hU
  have Uc (n : ℕ) : Continuous (U n) := (UQ n).1.continuous
  have UH (n : ℕ) := actualNewton_mollifier_Holder u hu α C (r n) hH
  have hold (n : ℕ) (y z : SpaceModel) : |(U n-u) y-(U n-u) z|≤(2*C)*‖y-z‖^α := by
    change |(U n y-u y)-(U n z-u z)|≤_
    rw [show (U n y-u y)-(U n z-u z)=(U n y-U n z)-(u y-u z) by ring]
    exact ((abs_sub _ _).trans (add_le_add (UH n y z) (hH y z))).trans_eq (by ring)
  have diffSupp (n : ℕ) : tsupport (U n-u)⊆closedBall (0:SpaceModel) (S+1) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra h
    have h₁ : y∉tsupport (U n) := fun q=>h ((closedBall_subset_closedBall
      (by linarith only [hr₁ n])).trans (Subset.rfl) ((UQ n).2.2.1 q))
    have h₂ : y∉tsupport u := fun q=>h (closedBall_subset_closedBall (by linarith) (hS q))
    exact hy (by
      change U n y-u y=0
      rw [image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,sub_zero])
  have iU (n : ℕ) : Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource (U n) x y) :=
    actualNewton_compensated_raw_integrable (U n) (Uc n).measurable x α (S+r n) B C hα
      (UQ n).2.2.1 hB (UQ n).2.2.2 hC (fun y=>by
        simpa only [show x-y-x= -y by abel,norm_neg] using UH n (x-y) x) i j
  have iu : Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource u x y) :=
    actualNewton_compensated_raw_integrable u hu.measurable x α S B C hα hS hB hU hC (fun y=>by
      simpa only [show x-y-x= -y by abel,norm_neg] using hH (x-y) x) i j
  have E₀ : Tendsto E atTop (𝓝 0) := by
    have c : ContinuousAt (fun s : ℝ=>s^α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
    simpa only [E,Function.comp_apply,Real.zero_rpow hα.ne',mul_zero] using (c.tendsto.comp r₀).const_mul C
  have M₀ : Tendsto M (𝓝 0) (𝓝 0) := by
    have c : ContinuousAt (fun s : ℝ=>2*s) 0 := (continuous_const.mul continuous_id).continuousAt
    have h := ((c.rpow_const (Or.inr hα.le)).tendsto.div_const α).const_mul (4*(2*C))
    simpa only [M,mul_zero,Real.zero_rpow hα.ne',zero_div] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,W⟩ := Metric.mem_nhds_iff.1 (M₀ (Iio_mem_nhds (by positivity : 0<ε/2)))
  let a := min (δ/2) (1:ℝ)
  have ha : 0<a := lt_min (by positivity) zero_lt_one
  have haR : a≤R := (min_le_right _ _).trans R₁
  have small : M a<ε/2 := W (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    exact (min_le_left _ _).trans_lt (by linarith only [hδ]))
  let Z := 2*(∫ y in graphNewtonCenteredOpenClosedAnnulus 0 a R,|graphNewtonHessian y i j|)+1/3
  have V : Tendsto (fun n=>E n*Z) atTop (𝓝 0) :=
    by simpa only [zero_mul] using E₀.mul_const Z
  filter_upwards [V (Iio_mem_nhds (by positivity : 0<ε/2))] with n hn
  have bound (y : SpaceModel) : |(U n-u) y|≤E n := actualNewton_mollifier_uniform_approximation
    u hu α C (r n) (hr n).le hα.le hC hH y
  have H := actualNewton_actual_two_scale_nonnegative_cap (U n-u) ((Uc n).sub hu).measurable
    x α a R (S+1) (E n) (2*C) hα ha haR R₁ RM (diffSupp n)
    (mul_nonneg hC (Real.rpow_nonneg (hr n).le _)) bound (by positivity)
    (fun y=>by simpa only [show x-y-x= -y by abel,norm_neg] using hold n (x-y) x) i j
  rw [actualNewton_compensated_sub_same (U n) u x i j (iU n) iu] at H
  rw [Real.dist_eq]
  change _≤M a+E n*Z at H
  change E n*Z<ε/2 at hn
  exact H.trans_lt (by linarith only [small,hn])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_compensated_mollified_tendsto_same
