import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_WEAK_JACOBI_R2
import TOD6_HORIZON_ACTUAL_WEAK_STRONG_MINIMUM_R2

/-! The same nonnegative restricted Killing lapse vanishes in
the inner ball if it vanishes at its center. The actual Jacobi
potential need not have a sign, including for the conformally
changed stationary metric. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

set_option maxHeartbeats 1750000 in
theorem actualGraph_same_native_Jacobi_lapse_zero_on_inner_ball
    (h : SpatialCov2) (q Q : SpaceModel→ℝ) (r C M D : ℝ)
    (r₀ : 0<r) (r₁ : r≤1) (C₀ : 0<C) (M₀ : 0≤M) (D₀ : 0≤D)
    (W : ActualGraphNativeJacobiWeakBall h q Q (2*r)) (zero : q 0=0) :
    let K := closedBall (0:SpaceModel) (2*r)
    let μ := (volume : Measure SpaceModel).restrict K
    (∀ i j,AEStronglyMeasurable (fun x=>actualGraphNativeJacobiCoefficient h x i j) μ) →
    AEStronglyMeasurable (fun x=>actualHorizontalChartDensity h x*Q x) μ →
    (∀ᵐ x ∂μ,∀ i j,|actualGraphNativeJacobiCoefficient h x i j|≤M) →
    (∀ᵐ x ∂μ,|actualHorizontalChartDensity h x*Q x|≤D) →
    (∀ᵐ x ∂μ,∀ a : SpaceModel,C*‖a‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,actualGraphNativeJacobiCoefficient h x i j*a j)*a i) →
    EqOn q 0 (ball (0:SpaceModel) (r/4)) := by
  intro K μ hA hd bA bd E
  let b : SpaceModel→Ix3→ℝ := 0
  have bM (i : Ix3) : AEStronglyMeasurable (fun x=>b x i) μ :=
    aestronglyMeasurable_const
  have bB : ∀ᵐ x ∂μ,∀ i : Ix3,|b x i|≤(0:ℝ) := by
    exact Eventually.of_forall (fun _ _=>by simp [b])
  have v₀ : W.v 0=0 :=
    ((W.same 0 (mem_closedBall_self (by positivity))).eq_of_nhds).trans zero
  have Z := horizon_actual_nonnegative_weak_zero_on_smaller_ball
    (actualGraphNativeJacobiCoefficient h) b b (fun x=>actualHorizontalChartDensity h x*Q x)
    W.v W.vLip W.vBounds v₀ r₀ r₁ C₀ M₀
    (show (0:ℝ)≤0 from le_rfl) (show (0:ℝ)≤0 from le_rfl) D₀
    hA bM bM hd bA bB bB bd E (by
      intro f F fLip F₀ S
      simpa only [b,Pi.zero_apply,zero_mul,add_zero,Finset.sum_const_zero,zero_add]
        using W.weak f F fLip F₀ S)
  intro x X
  have xK : x∈K := closedBall_subset_closedBall (show r/4≤2*r by linarith only [r₀])
    (ball_subset_closedBall X)
  exact (W.same x xK).eq_of_nhds.symm.trans (Z X)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_native_Jacobi_lapse_zero_on_inner_ball
