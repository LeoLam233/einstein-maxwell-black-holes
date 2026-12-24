import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_HOLDER_JET_COMPOSITION_R2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual finite family of smooth flux maps is used on
one fixed compact convex subset of its true pressure domain.
The bound is on the true joint Fréchet derivative, before
inserting any Hessian of the solved spatial graph. -/
theorem c30rTod5_the_same_smooth_flux_family_on_its_compact_convex_domain_has_one_joint_derivative_bound_and_lipschitz_constant
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (O K:Set E)(Oo:IsOpen O)(Kc:IsCompact K)(Kv:Convex ℝ K)(KO:K⊆O)
    (F:Ix3→E→ℝ)(FS:∀i,ContDiffOn ℝ ∞ (F i) O):
    ∃M≥0,(∀i,∀x∈K,‖fderiv ℝ (F i) x‖≤M) ∧
    ∀ i,∀x∈K,∀y∈K,‖fderiv ℝ (F i) x-fderiv ℝ (F i) y‖≤M*‖x-y‖:=by
  let D:=fun i=>fderiv ℝ (F i)
  have Dinf(i:Ix3):ContDiffOn ℝ ∞ (D i) O:=
    (FS i).fderiv_of_isOpen Oo (m:=∞) (by simp)
  have Do(i:Ix3)(x:E)(X:x∈K):DifferentiableAt ℝ (D i) x:=
    ((Dinf i).contDiffAt (Oo.mem_nhds (KO X))).differentiableAt (by simp)
  have BD(i:Ix3):∃m≥0,∀x∈K,‖D i x‖≤m ∧ ‖fderiv ℝ (D i) x‖≤m:=by
    have C₁:ContinuousOn (fun x=>‖D i x‖) K:=(Dinf i).continuousOn.norm.mono KO
    have C₂:ContinuousOn (fun x=>‖fderiv ℝ (D i) x‖) K:=
      ((Dinf i).continuousOn_fderiv_of_isOpen Oo (by simp)).norm.mono KO
    obtain ⟨a,A⟩:=Kc.bddAbove_image C₁
    obtain ⟨b,B⟩:=Kc.bddAbove_image C₂
    refine ⟨max 0 (max a b),le_max_left _ _,fun x X=>⟨?_,?_⟩⟩
    · exact (A ⟨x,X,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (B ⟨x,X,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  choose m m0 mB using BD
  let M:=∑ i:Ix3,m i
  have e(i:Ix3):m i≤M:=Finset.single_le_sum (fun j _=>m0 j) (Finset.mem_univ i)
  refine ⟨M,Finset.sum_nonneg (fun i _=>m0 i),fun i x X=>(mB i x X).1.trans (e i),?_⟩
  intro i x X y Y
  exact Kv.norm_image_sub_le_of_norm_fderiv_le (Do i)
    (fun z Z=>(mB i z Z).2.trans (e i)) Y X

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_smooth_flux_family_on_its_compact_convex_domain_has_one_joint_derivative_bound_and_lipschitz_constant
