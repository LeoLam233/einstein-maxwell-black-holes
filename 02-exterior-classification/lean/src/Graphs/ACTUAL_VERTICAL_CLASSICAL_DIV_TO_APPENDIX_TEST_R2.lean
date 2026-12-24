import TOD2_NORM_HARMONIC_ACTUAL_CLASSICAL_TO_WEAK_TEST_R4
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2
import integration_tod3.SpinActualNativeSpinCurrent

/-! The vertical chart's actual inhomogeneous classical equation
is the original Appendix weak equation, with no sign change and
with tests compactly supported in the actual chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1200000 in
theorem actualGraph_written_nonstationary_source_is_same_appendix_test
    (Ω : Opens SpaceModel) (A : Ix3→SpaceModel→ℝ) (S : SpaceModel→ℝ)
    (AC : ∀ i,ContDiffOn ℝ 1 (A i) Ω)
    (SC : ContinuousOn S Ω)
    (D : ∀ x∈Ω,(∑ i : Ix3,chartDirectional (endUnitAxis i) (A i) x)=S x)
    (φ : SpaceModel→ℝ) (φC : ContDiff ℝ ∞ φ) (φK : HasCompactSupport φ)
    (φΩ : tsupport φ⊆Ω) :
    (∫ x,stationaryGraphWeakIntegrand (fun y i=>A i y) S φ x)=0 := by
  let P := fun i x=>chartDirectional (endUnitAxis i) (A i) x
  have IC (i : Ix3) : ContinuousOn (P i) Ω := by
    unfold P chartDirectional
    have C := (AC i).fderiv_of_isOpen Ω.isOpen (m:=0) (by simp)
    exact C.continuousOn.clm_apply continuousOn_const
  have AI (i : Ix3) : LocallyIntegrableOn (A i) Ω volume :=
    (AC i).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have PI (i : Ix3) : LocallyIntegrableOn (P i) Ω volume :=
    (IC i).locallyIntegrableOn Ω.isOpen.measurableSet
  have W (i : Ix3) : TestedWeakDerivative volume Ω (endUnitAxis i) (A i) (P i) :=
    norm_actual_classical_chart_derivative_is_same_weak volume Ω (A i) (P i) (endUnitAxis i)
      (fun x X=>((AC i).contDiffAt (Ω.isOpen.mem_nhds X)).differentiableAt (by simp))
      (AI i) (PI i) (fun _ _=>rfl)
  have T : SmoothLocalTest Ω φ := ⟨φC,φK,φΩ⟩
  have E := norm_actual_classical_divergence_is_same_variational volume Ω endUnitAxis A P S W AI PI D φ T
  have I (i : Ix3) : Integrable (fun x=>A i x*fderiv ℝ φ x (endUnitAxis i)) volume := by
    convert (T.directional (endUnitAxis i)).integrable_mul (AI i) using 1
    funext x
    rw [mul_comm]
    rfl
  have G := T.integrable_mul (SC.locallyIntegrableOn (μ:=volume) Ω.isOpen.measurableSet)
  unfold stationaryGraphWeakIntegrand
  rw [integral_add (integrable_finsetSum _ (fun i _=>I i)) (by simpa only [mul_comm] using G)]
  have H : (fun x=>∑ i : Ix3,A i x*(fderiv ℝ φ x) (endUnitAxis i))=
      fun x=>∑ i : Ix3,chartDirectional (endUnitAxis i) φ x*A i x := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [H,E]
  have G' : (fun x=>S x*φ x)=(fun x=>φ x*S x) := funext (fun x=>mul_comm _ _)
  rw [G',neg_add_cancel]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_written_nonstationary_source_is_same_appendix_test