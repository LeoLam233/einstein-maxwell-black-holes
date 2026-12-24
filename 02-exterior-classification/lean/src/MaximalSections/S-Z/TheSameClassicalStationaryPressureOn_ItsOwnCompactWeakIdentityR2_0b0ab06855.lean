import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The classical density of a single actual graph yields exactly its
own weak equation against the real compactly supported tests.
No extension changes a tested derivative. -/
theorem c30rTod5_the_actual_classical_stationary_flux_zero_pays_its_own_original_compact_tests
    (O:Opens SpaceModel)(A:SpaceModel→Ix3→ℝ)
    (diff:∀ i,ContDiffOn ℝ 1 (fun y=>A y i) O)
    (law:∀ x∈O,∑i:Ix3,chartDirectional (endUnitAxis i) (fun y=>A y i) x=0)
    (φ:SpaceModel→ℝ)(t:SmoothLocalTest O φ):
    (∫ x,stationaryGraphWeakIntegrand A 0 φ x)=0:=by
  let D:=fun (i:Ix3) x=>chartDirectional (endUnitAxis i) (fun y=>A y i) x
  let a:=fun (i:Ix3) x=>chartDirectional (endUnitAxis i) φ x*A x i
  let b:=fun (i:Ix3) x=>φ x*D i x
  have ia(i:Ix3):Integrable (a i) volume:=
    (t.directional (endUnitAxis i)).integrable_mul ((diff i).continuousOn.locallyIntegrableOn O.isOpen.measurableSet)
  have dc(i:Ix3):ContinuousOn (D i) O:=
    ((diff i).fderiv_of_isOpen O.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const
  have ib(i:Ix3):Integrable (b i) volume:=
    t.integrable_mul ((dc i).locallyIntegrableOn O.isOpen.measurableSet)
  have pair(i:Ix3):(∫ x,b i x)+(∫ x,a i x)=0:=
    actualGraph_integrate_smooth_flux_on_test O (endUnitAxis i) (fun y=>A y i) φ t (diff i)
  have exactB:(fun x=>∑i:Ix3,b i x)=fun _=>(0:ℝ):=by
    funext x
    by_cases hx:x∈O
    · change ∑i:Ix3,φ x*D i x=0
      rw [←Finset.mul_sum,law x hx,mul_zero]
    · have off:x∉tsupport φ:=fun w=>hx (t.2.2 w)
      have Z:φ x=0:=image_eq_zero_of_notMem_tsupport off
      simp only [b,Z,zero_mul,Finset.sum_const_zero]
  have sumB:(∑i:Ix3,∫ x,b i x)=0:=by
    rw [←integral_finsetSum Finset.univ (fun i _=>ib i),exactB,integral_zero]
  have wr:(fun x=>stationaryGraphWeakIntegrand A 0 φ x)=fun x=>∑i:Ix3,a i x:=by
    funext x
    simp only [stationaryGraphWeakIntegrand,Pi.zero_apply,zero_mul,add_zero,a,chartDirectional]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [wr,integral_finsetSum Finset.univ (fun i _=>ia i)]
  have EE:∑i:Ix3,((∫ x,b i x)+(∫ x,a i x))=0:=by simp only [pair,Finset.sum_const_zero]
  rw [Finset.sum_add_distrib,sumB,zero_add] at EE
  exact EE

#print axioms c30rTod5_the_actual_classical_stationary_flux_zero_pays_its_own_original_compact_tests
end
end EMClassification.Tod4

