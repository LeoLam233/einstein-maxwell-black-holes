import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORM_DERIVATIVE_LIMIT_R3

/-! Actual derivatives of local uniform chart limits. Only the
derivative slots need uniform convergence in the same open chart;
the defining values may be obtained pointwise from the physical
Newton integral. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_native_local_uniform_three_derivative_reads
    (U : Opens SpaceModel) (f : ℕ→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (v : ℕ→SpaceModel→Ix3→ℝ) (V : SpaceModel→Ix3→ℝ)
    (hu : ∀ x∈U,Tendsto (fun n=>f n x) atTop (𝓝 (u x)))
    (hv : ∀ i : Ix3,TendstoUniformlyOn (fun n x=>v n x i) (fun x=>V x i) atTop U)
    (df : ∀ n x,x∈U→DifferentiableAt ℝ (f n) x)
    (read : ∀ n x,x∈U→∀ i,fderiv ℝ (f n) x (endUnitAxis i)=v n x i) :
    ∀ x∈U,HasFDerivAt u (actualGraphDerivativeAssemble V x) x := by
  have H : TendstoUniformlyOn (fun n x=>actualGraphDerivativeAssemble (v n) x)
      (actualGraphDerivativeAssemble V) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h (i : Ix3) : ∀ᶠ n in atTop,∀ x∈U,dist (V x i) (v n x i)<ε/3 :=
      Metric.tendstoUniformlyOn_iff.mp (hv i) (ε/3) (by positivity)
    filter_upwards [Filter.eventually_all.mpr h] with n hn x hx
    refine (actualGraph_assemble_difference_dist V (v n) x).trans_lt ?_
    have H' := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset Ix3).Nonempty)
      (fun i _=>hn i x hx)
    have j : (∑ _i : Ix3,ε/3)=ε := by simp; ring
    exact H'.trans_eq j
  intro y hy
  refine hasFDerivAt_of_tendstoUniformlyOn U.isOpen H ?_ hu hy
  intro n x hx
  have E : actualGraphDerivativeAssemble (v n) x=fderiv ℝ (f n) x := by
    have W := actualGraph_assemble_axes_exact (fderiv ℝ (f n) x) x
    have E' : actualGraphDerivativeAssemble (v n) x=
      actualGraphDerivativeAssemble (fun _ i=>fderiv ℝ (f n) x (endUnitAxis i)) x := by
      unfold actualGraphDerivativeAssemble
      simp_rw [read n x hx]
    exact E'.trans W
  rw [E]
  exact (df n x hx).hasFDerivAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_local_uniform_three_derivative_reads
