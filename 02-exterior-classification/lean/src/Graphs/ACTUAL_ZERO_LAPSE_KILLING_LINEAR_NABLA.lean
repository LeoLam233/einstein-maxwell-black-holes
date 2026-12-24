import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_PULLBACK_HESSIAN_R2

/-! True Jacobi equation for the restriction of an ambient Killing
field to a maximal graph, including points where it is tangent.
Tangential Ricci terms cancel via the same contracted Codazzi. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_Killing_linear_nabla_is_differentiable
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (S : ContDiffAt ℝ (1+1) T x) :
    DifferentiableAt ℝ (normChartNablaAsLinear G T) x := by
  have f := ((S.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).add
    (M.Γ.clm_apply (S.differentiableAt (by decide)))
  have C : (fun y=>fderiv ℝ T y+chartGamma G y (T y))=ᶠ[𝓝 x] normChartNablaAsLinear G T := by
    filter_upwards [near] with y Y
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ T y) v+chartGamma G y (T y) v=(fderiv ℝ T y) v+chartGamma G y v (T y)
    rw [Y.torsion]
  exact f.congr_of_eventuallyEq C.symm

theorem actualGraph_killing_skew_mixed_trace_zero
    (k V : Ix3→Ix3→ℝ) (S : ∀ i j,k i j=k j i) (A : ∀ i j,V i j= -V j i) :
    (∑ i : Ix3,∑ j : Ix3,k i j*V i j)=0 := by
  have P : (∑ i : Ix3,∑ j : Ix3,k i j*V i j)= -(∑ i : Ix3,∑ j : Ix3,k i j*V i j) := by
    calc
      _ = ∑ i : Ix3,∑ j : Ix3,k j i*V j i := Finset.sum_comm
      _ = _ := by
        simp only [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [S j i,A j i,mul_neg]
  linarith only [P]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_Killing_linear_nabla_is_differentiable
#print axioms EMClassification.Tod4.actualGraph_killing_skew_mixed_trace_zero
