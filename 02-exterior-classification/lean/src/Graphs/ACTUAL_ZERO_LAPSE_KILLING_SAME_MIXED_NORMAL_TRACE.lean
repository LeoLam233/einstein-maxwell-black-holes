import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_LINEAR_NABLA

/-! The two first-derivative terms in the Hessian of the
physical Killing lapse have zero trace, exactly because the
same second form is symmetric and the same Killing derivative
is skew. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxRecDepth 3400 in
theorem actualGraph_Killing_mixed_normal_trace_vanishes_on_same_graph
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j n : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (k : Ix3→Ix3→ℝ)
    (M : MetricConnectionAt G (j x)) (TK : normKillingNear G T (j x))
    (hj : DifferentiableAt ℝ j x) (hT : DifferentiableAt ℝ T (j x))
    (W : ∀ i,normCutPullNabla G j n x (z i)=
      ∑ l : Ix3,k i l • fderiv ℝ j x (z l))
    (S : ∀ i l,k i l=k l i) :
    (∑ i : Ix3,chartB G (j x) (normCutPullNabla G j n x (z i))
      (normCutPullNabla G j (T∘j) x (z i)))=0 := by
  let g := chartB G (j x)
  let e := fun i : Ix3=>fderiv ℝ j x (z i)
  let Y := fun i : Ix3=>normChartNabla G T (j x) (e i)
  let d := fun i l : Ix3=>g (e l) (Y i)
  have s (i l : Ix3) : d i l= -d l i := by
    have h := TK.self_of_nhds (e i) (e l)
    change g (Y i) (e l)+g (e i) (Y l)=0 at h
    rw [M.symm (Y i) (e l)] at h
    change d i l+d l i=0 at h
    linarith only [h]
  have e' (i : Ix3) : normCutPullNabla G j (T∘j) x (z i)=Y i :=
    actualGraph_Killing_pullback_first_by_same_immersion G T j x (z i) hj hT
  have P (i : Ix3) : chartB G (j x) (normCutPullNabla G j n x (z i))
      (normCutPullNabla G j (T∘j) x (z i))=∑ l : Ix3,k i l*d i l := by
    rw [W i,e' i]
    change g (∑ l : Ix3,k i l • e l) (Y i)=_
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,d]
  simp_rw [P]
  exact actualGraph_killing_skew_mixed_trace_zero k d S s

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_mixed_normal_trace_vanishes_on_same_graph
