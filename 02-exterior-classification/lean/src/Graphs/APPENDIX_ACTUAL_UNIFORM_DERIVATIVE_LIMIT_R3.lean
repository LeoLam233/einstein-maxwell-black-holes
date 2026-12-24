import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_DERIVATIVE_R2
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform limits of the genuine three Euclidean chart slots
give one Fréchet derivative on the original chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_assemble_axes_exact (A : SpaceModel→L[ℝ]ℝ) (x : SpaceModel) :
    actualGraphDerivativeAssemble (fun _ i=>A (endUnitAxis i)) x=A := by
  ext d
  rw [actualGraphDerivativeAssemble_reads]
  have E := congrArg A (sum_smul_endUnitAxis d)
  simpa only [map_sum,map_smul,smul_eq_mul] using E

theorem actualGraph_assemble_difference_dist
    (V W : SpaceModel→Ix3→ℝ) (x : SpaceModel) :
    dist (actualGraphDerivativeAssemble V x) (actualGraphDerivativeAssemble W x)≤
      ∑ i : Ix3,dist (V x i) (W x i) := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _=>dist_nonneg))
  intro d
  rw [sub_apply,actualGraphDerivativeAssemble_reads,actualGraphDerivativeAssemble_reads,
    Real.norm_eq_abs,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul,Real.dist_eq,mul_comm |d i|]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d i)
    (abs_nonneg _)

theorem actualGraph_fréchet_uniform_same_three_slopes
    (f : ℕ→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (v : ℕ→SpaceModel→Ix3→ℝ) (V : SpaceModel→Ix3→ℝ)
    (hu : TendstoUniformly f u atTop) (hv : ∀ i : Ix3,TendstoUniformly (fun n x=>v n x i) (fun x=>V x i) atTop)
    (df : ∀ n,Differentiable ℝ (f n))
    (read : ∀ n x i,fderiv ℝ (f n) x (endUnitAxis i)=v n x i) :
    ∀ x,HasFDerivAt u (actualGraphDerivativeAssemble V x) x := by
  have H : TendstoUniformly (fun n x=>actualGraphDerivativeAssemble (v n) x)
      (actualGraphDerivativeAssemble V) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h (i : Ix3) : ∀ᶠ n in atTop,∀ x,dist (V x i) (v n x i)<ε/3 :=
      Metric.tendstoUniformly_iff.mp (hv i) (ε/3) (by positivity)
    filter_upwards [Filter.eventually_all.mpr h] with n hn x
    refine (actualGraph_assemble_difference_dist V (v n) x).trans_lt ?_
    have H' := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset Ix3).Nonempty)
      (fun i _=>hn i x)
    have j : (∑ _i : Ix3,ε/3)=ε := by simp; ring
    exact H'.trans_eq j
  refine hasFDerivAt_of_tendstoUniformly H ?_ (fun x=>hu.tendsto_at x)
  intro n x
  have E : actualGraphDerivativeAssemble (v n) x=fderiv ℝ (f n) x := by
    have W := actualGraph_assemble_axes_exact (fderiv ℝ (f n) x) x
    have E' : actualGraphDerivativeAssemble (v n) x=
      actualGraphDerivativeAssemble (fun _ i=>fderiv ℝ (f n) x (endUnitAxis i)) x := by
      unfold actualGraphDerivativeAssemble
      simp_rw [read]
    exact E'.trans W
  rw [E]
  exact (df n x).hasFDerivAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_assemble_axes_exact
#print axioms EMClassification.Tod4.actualGraph_assemble_difference_dist
#print axioms EMClassification.Tod4.actualGraph_fréchet_uniform_same_three_slopes
