import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! Source-only correction of one differentiated graph equation.
The original graph, original A, and original tests stay fixed.
The actual signed scalar is subtracted via an actual divergence
field, so no derivative of that scalar is ever taken. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_same_scalar_divergence_cancels_on_tests
    (Ω : Opens SpaceModel) (V : Ix3→SpaceModel→ℝ) (G : SpaceModel→ℝ)
    (vC : ∀ i,ContDiff ℝ 1 (V i))
    (trace : ∀ x∈Ω,(∑ i : Ix3,chartDirectional (endUnitAxis i) (V i) x)=G x) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      Integrable (stationaryGraphWeakIntegrand (fun x i=>V i x) G φ) volume ∧
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>V i x) G φ x)=0 := by
  intro φ hφ
  let P := fun i x=>φ x*chartDirectional (endUnitAxis i) (V i) x+
    chartDirectional (endUnitAxis i) φ x*V i x
  have I (i : Ix3) : Integrable (P i) volume := by
    have cV : Continuous (chartDirectional (endUnitAxis i) (V i)) :=
      ((vC i).continuous_fderiv (by simp)).clm_apply continuous_const
    have cφ : Continuous (chartDirectional (endUnitAxis i) φ) := ((hφ.directional _).1).continuous
    exact ((hφ.1.continuous.mul cV).integrable_of_hasCompactSupport hφ.2.1.mul_right).add
      ((cφ.mul (vC i).continuous).integrable_of_hasCompactSupport (hφ.directional _).2.1.mul_right)
  have h (x : SpaceModel) :
      stationaryGraphWeakIntegrand (fun y i=>V i y) G φ x=∑ i : Ix3,P i x := by
    unfold stationaryGraphWeakIntegrand P
    by_cases hx : x∈Ω
    · rw [Finset.sum_add_distrib,←Finset.mul_sum,trace x hx]
      have e : (∑ i : Ix3,V i x*(fderiv ℝ φ x) (endUnitAxis i))=
          ∑ i : Ix3,chartDirectional (endUnitAxis i) φ x*V i x := by
        apply Finset.sum_congr rfl
        intro i _
        change V i x*chartDirectional (endUnitAxis i) φ x=chartDirectional (endUnitAxis i) φ x*V i x
        ring
      change (∑ i : Ix3,V i x*(fderiv ℝ φ x) (endUnitAxis i))+G x*φ x=
        φ x*G x+(∑ i : Ix3,chartDirectional (endUnitAxis i) φ x*V i x)
      rw [e]
      ring
    · have o : x∉tsupport φ := fun s=>hx (hφ.2.2 s)
      have d : fderiv ℝ φ x=0 := fderiv_of_notMem_tsupport ℝ o
      simp [chartDirectional,d,image_eq_zero_of_notMem_tsupport o]
  have Z (i : Ix3) : (∫ x,P i x)=0 := by
    unfold P
    rw [integral_add]
    · exact actualGraph_integrate_smooth_flux_on_test Ω (endUnitAxis i) (V i) φ hφ (vC i).contDiffOn
    · have cV : Continuous (chartDirectional (endUnitAxis i) (V i)) :=
        ((vC i).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hφ.1.continuous.mul cV).integrable_of_hasCompactSupport hφ.2.1.mul_right
    · exact ((hφ.directional _).1.continuous.mul (vC i).continuous).integrable_of_hasCompactSupport
        (hφ.directional _).2.1.mul_right
  have e : stationaryGraphWeakIntegrand (fun y i=>V i y) G φ=fun x=>∑ i : Ix3,P i x := funext h
  rw [e]
  refine ⟨integrable_finsetSum _ (fun i _=>I i),?_⟩
  rw [integral_finsetSum _ (fun i _=>I i)]
  simp only [Z,Finset.sum_const_zero]

theorem actualGraph_actual_scalar_source_to_corrected_weak_flux
    (Ω : Opens SpaceModel) (F : SpaceModel→Ix3→ℝ) (G : SpaceModel→ℝ)
    (V : Ix3→SpaceModel→ℝ) (vC : ∀ i,ContDiff ℝ 1 (V i))
    (trace : ∀ x∈Ω,(∑ i : Ix3,chartDirectional (endUnitAxis i) (V i) x)=G x)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      Integrable (stationaryGraphWeakIntegrand F G φ) volume ∧
      (∫ x,stationaryGraphWeakIntegrand F G φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F y i-V i y) (fun _=>0) φ x)=0 := by
  intro φ hφ
  obtain ⟨I,hI⟩ := weak φ hφ
  obtain ⟨J,hJ⟩ := actualGraph_same_scalar_divergence_cancels_on_tests Ω V G vC trace φ hφ
  have e : stationaryGraphWeakIntegrand (fun y i=>F y i-V i y) (fun _=>0) φ=
      fun x=>stationaryGraphWeakIntegrand F G φ x-stationaryGraphWeakIntegrand (fun y i=>V i y) G φ x := by
    funext x
    unfold stationaryGraphWeakIntegrand
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    ring
  rw [e,integral_sub I J,hI,hJ,sub_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_scalar_divergence_cancels_on_tests
#print axioms EMClassification.Tod4.actualGraph_actual_scalar_source_to_corrected_weak_flux
