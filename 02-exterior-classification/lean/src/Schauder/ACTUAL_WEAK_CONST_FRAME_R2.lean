import TOD4_SCHAUDER_ACTUAL_NATIVE_WEAK_DIRECTION
import TOD4_SCHAUDER_ACTUAL_AFFINE_LOCAL_MEASURE

/-! Fixed spatial frame rows commute with the tested weak
derivative. This gives both actual weak affine jets
without changing or doubling the original unknown. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_const_row_memLp_two
    {μ : Measure SpaceModel} (c : Ix3→ℝ) (g : Ix3→SpaceModel→ℝ)
    (G : ∀ j,MemLp (g j) 2 μ) :
    MemLp (fun x=>∑ j : Ix3,c j*g j x) 2 μ := by
  have f (j : Ix3) : MemLp (fun x=>c j*g j x) 2 μ := by
    apply (G j).of_le_mul (aestronglyMeasurable_const.mul (G j).aestronglyMeasurable)
    exact Eventually.of_forall (fun x=>by
      change ‖c j*g j x‖≤‖c j‖*‖g j x‖
      rw [norm_mul])
  simp only [Fin.sum_univ_three]
  exact ((f 0).add (f 1)).add (f 2)

theorem actualGraph_tested_weak_derivative_const_row
    (Ω : Opens SpaceModel) (u g : Ix3→SpaceModel→ℝ) (c : Ix3→ℝ) (v : SpaceModel)
    (ui : ∀ j,LocallyIntegrableOn (u j) Ω (volume : Measure SpaceModel))
    (gi : ∀ j,LocallyIntegrableOn (g j) Ω (volume : Measure SpaceModel))
    (h : ∀ j,TestedWeakDerivative volume Ω v (u j) (g j)) :
    TestedWeakDerivative volume Ω v (fun x=>∑ j : Ix3,c j*u j x)
      (fun x=>∑ j : Ix3,c j*g j x) := by
  intro p hp
  have A (q : SpaceModel→ℝ) (hq : SmoothLocalTest Ω q) (a : Ix3→SpaceModel→ℝ)
      (ha : ∀ j,LocallyIntegrableOn (a j) Ω (volume : Measure SpaceModel)) :
      (∫ x,q x*(∑ j : Ix3,c j*a j x))=∑ j : Ix3,c j*(∫ x,q x*a j x) := by
    have H (x : SpaceModel) : q x*(∑ j : Ix3,c j*a j x)=∑ j : Ix3,c j*(q x*a j x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [H]
    rw [integral_finsetSum _ (fun j _=>(hq.integrable_mul (ha j)).const_mul (c j))]
    simp_rw [integral_const_mul]
  rw [A p hp g gi,A (chartDirectional v p) (hp.directional v) u ui]
  have E (j : Ix3) := h j p hp
  simp_rw [E,mul_neg,Finset.sum_neg_distrib]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_const_row_memLp_two
#print axioms EMClassification.Tod4.actualGraph_tested_weak_derivative_const_row
