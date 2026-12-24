import NULL_AREA_DIVERGENCE_PRODUCT_RULE_R6
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The exact written Levi-Civita divergence is linear in
differentiable vector-field germs. -/
theorem nullArea_chartDivergence_add (G : Cov2) {V W : SpaceTimeModel → SpaceTimeModel}
    {x : SpaceTimeModel} (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    chartVectorDivergence G (fun y => V y+W y) x =
      chartVectorDivergence G V x + chartVectorDivergence G W x := by
  have hp (i : Ix4) : chartPartial (fun y => (V y+W y) i) x i =
      chartPartial (fun y => V y i) x i + chartPartial (fun y => W y i) x i := by
    have h₁ : DifferentiableAt ℝ (fun y => V y i) x := (axisRead i).differentiableAt.comp x hV
    have h₂ : DifferentiableAt ℝ (fun y => W y i) x := (axisRead i).differentiableAt.comp x hW
    change fderiv ℝ ((fun y => V y i) + fun y => W y i) x (eAxis i) = _
    rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv]
    rfl
  unfold chartVectorDivergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp]
  have he : (∑ j, christoffel G x i i j * (V x + W x) j) =
      (∑ j, christoffel G x i i j * V x j) + ∑ j, christoffel G x i i j * W x j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_add _ _ _
  rw [he]
  abel

/-- The genuine compactly supported chart test field can be split
before computing the divergence. No factor is moved outside a
differential operator. -/
theorem nullArea_chartDivergence_finset {ι : Type*} (G : Cov2) (s : Finset ι)
    (X : ι → SpaceTimeModel → SpaceTimeModel) {x : SpaceTimeModel}
    (hX : ∀ i ∈ s, DifferentiableAt ℝ (X i) x) :
    chartVectorDivergence G (fun y => ∑ i ∈ s, X i y) x =
      ∑ i ∈ s, chartVectorDivergence G (X i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,chartVectorDivergence,chartPartial,PiLp.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero]
    have hz : fderiv ℝ (fun _ : SpaceTimeModel => (0:ℝ)) x = 0 :=
      (hasFDerivAt_const (0:ℝ) x).fderiv
    simp only [hz,zero_apply,Finset.sum_const_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hx : DifferentiableAt ℝ (X i) x := hX i (Finset.mem_insert_self _ _)
    have ht : ∀ j ∈ s, DifferentiableAt ℝ (X j) x :=
      fun j hj => hX j (Finset.mem_insert_of_mem hj)
    have hsum : DifferentiableAt ℝ (fun y => ∑ j ∈ s, X j y) x :=
      DifferentiableAt.fun_sum fun j hj => ht j hj
    rw [nullArea_chartDivergence_add G hx hsum,ih ht]

end
end EMClassification
#print axioms EMClassification.nullArea_chartDivergence_add
#print axioms EMClassification.nullArea_chartDivergence_finset
