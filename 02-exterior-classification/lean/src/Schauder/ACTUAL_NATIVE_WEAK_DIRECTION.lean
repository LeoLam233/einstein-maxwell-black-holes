import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3
import integration_tod3.SpinActualWeakDerivative

/-! Every genuine weak directional derivative is the finite
linear combination of the same three original slots. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_weak_derivative_along_same_direction
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (g : Ix3→SpaceModel→ℝ)
    (ui : LocallyIntegrableOn u Ω (volume : Measure SpaceModel))
    (gi : ∀ j,LocallyIntegrableOn (g j) Ω (volume : Measure SpaceModel))
    (H : ∀ i,TestedWeakDerivative volume Ω (endUnitAxis i) u (g i))
    (v : SpaceModel) :
    TestedWeakDerivative volume Ω v u (fun x=>∑ i : Ix3,v i*g i x) := by
  intro φ hφ
  have e (x : SpaceModel) :
      chartDirectional v φ x=∑ i : Ix3,v i*chartDirectional (endUnitAxis i) φ x := by
    unfold chartDirectional
    conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
    simp only [map_smul,smul_eq_mul]
  have L : (∫ x,φ x*(∑ i : Ix3,v i*g i x))=∑ i : Ix3,v i*(∫ x,φ x*g i x) := by
    have Z (x : SpaceModel) : φ x*(∑ i : Ix3,v i*g i x)=∑ i : Ix3,v i*(φ x*g i x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [Z]
    rw [integral_finsetSum _ (fun i _=>(hφ.integrable_mul (gi i)).const_mul (v i))]
    simp_rw [integral_const_mul]
  have R : (∫ x,chartDirectional v φ x*u x)=
      ∑ i : Ix3,v i*(∫ x,chartDirectional (endUnitAxis i) φ x*u x) := by
    simp_rw [e,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _=>((hφ.directional (endUnitAxis i)).integrable_mul ui).const_mul (v i))]
    simp_rw [integral_const_mul]
  rw [L,R]
  have Q (i : Ix3) := H i φ hφ
  simp_rw [Q,mul_neg,Finset.sum_neg_distrib]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_weak_derivative_along_same_direction
