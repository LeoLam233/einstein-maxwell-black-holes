import TOD4_S1_ACTUAL_BOUNDED_CAUSAL_ARC_UNIFORM_SUBSEQUENCE

open Set Filter Function Metric
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- Uniform convergence in the separated source, not projection
alone, preserves a true moving endpoint in every shrinking
neighborhood of its specified original closed band. No Lipschitz
bound in an artificially chosen source metric is needed. -/
theorem actualS1_same_thickened_uniform_source_limit_keeps_its_moving_end_in_original_band
    {I X : Type*} [MetricSpace I] [MetricSpace X]
    (G : ℕ→I→ᵇX) (g : I→ᵇX) (L : Tendsto G atTop (𝓝 g))
    (s : ℕ→I) (t : I) (T : Tendsto s atTop (𝓝 t))
    (A : Set X) (Ac : IsClosed A)
    (ends : ∀ V : Set X,IsOpen V→A⊆V→∀ᶠ n in atTop,G n (s n)∈V) :
    g t∈A := by
  have J : Tendsto (fun n=>g (s n)) atTop (𝓝 (g t)) := (g.continuous.tendsto t).comp T
  have Lu : Tendsto (fun n=>dist (G n) g) atTop (𝓝 0) := by
    have L0 : Tendsto (fun _ : ℕ=>g) atTop (𝓝 g) := tendsto_const_nhds
    simpa only [dist_self] using L.dist L0
  have P : Tendsto (fun n=>G n (s n)) atTop (𝓝 (g t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε E
    filter_upwards [Lu.eventually (Iio_mem_nhds (half_pos E)),Metric.tendsto_nhds.mp J (ε/2) (half_pos E)] with n U Z
    have D : dist (G n (s n)) (g (s n)) ≤ dist (G n) g := by
      simpa only [NNReal.coe_one,one_mul] using (BoundedContinuousFunction.lipschitz_eval_const (s n)).dist_le_mul (G n) g
    linarith only [D,U,Z,dist_triangle (G n (s n)) (g (s n)) (g t)]
  by_contra X0
  obtain ⟨r,hr,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ac.isOpen_compl.mem_nhds X0)
  let V := (closedBall (g t) r)ᶜ
  have AV : A⊆V := fun x X Y=>H Y X
  obtain ⟨n,N,B⟩ := ((ends V isClosed_closedBall.isOpen_compl AV).and (P.eventually (ball_mem_nhds _ hr))).exists
  exact N (ball_subset_closedBall B)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_thickened_uniform_source_limit_keeps_its_moving_end_in_original_band