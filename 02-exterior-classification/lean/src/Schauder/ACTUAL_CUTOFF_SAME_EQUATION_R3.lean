import TOD4_SCHAUDER_ACTUAL_CUTOFF_WEAK_HESSIAN
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! The actual C30R cutoff equation ΔW=H+B:D²W.
It uses the same weak Hessian, matrix and cutoff on the original
chart; symmetry of A is used only when combining its two first
derivative product terms. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphCutSchauderH
    (η u source : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (x : SpaceModel) : ℝ :=
  η x*source x+
    2*(∑ i : Ix3,∑ j : Ix3,A x i j*chartDirectional (endUnitAxis i) η x*v j x)+
    u x*(∑ i : Ix3,∑ j : Ix3,A x i j*chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x)

def actualGraphCutSchauderB
    (χ : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (x : SpaceModel) (i j : Ix3) : ℝ :=
  χ x*((1:Matrix Ix3 Ix3 ℝ) i j-A x i j)

theorem actualGraph_actual_cutoff_Schauder_equation
    (η χ u source : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (w : Ix3→Ix3→SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (x : SpaceModel) (sym : ∀ i j,A x i j=A x j i)
    (eq : actualNewtonMatrixContraction A (fun x i j=>w i j x) x=source x)
    (hχ : χ x=1 ∨ ∀ i j,actualGraphWeakCutHessian η u v w i j x=0) :
    let K := fun x i j=>actualGraphWeakCutHessian η u v w i j x
    (∑ i : Ix3,K x i i)=actualGraphCutSchauderH η u source v A x+
      actualNewtonMatrixContraction (actualGraphCutSchauderB χ A) K x := by
  intro K
  have crossed : (∑ i : Ix3,∑ j : Ix3,A x i j*chartDirectional (endUnitAxis j) η x*v i x)=
      ∑ i : Ix3,∑ j : Ix3,A x i j*chartDirectional (endUnitAxis i) η x*v j x := by
    calc
      _ = ∑ j : Ix3,∑ i : Ix3,A x i j*chartDirectional (endUnitAxis j) η x*v i x :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [sym i j]
  have d : actualNewtonMatrixContraction A K x=actualGraphCutSchauderH η u source v A x := by
    unfold actualNewtonMatrixContraction K actualGraphWeakCutHessian actualGraphCutSchauderH
    have e (i j : Ix3) :
        A x i j*(η x*w i j x+chartDirectional (endUnitAxis i) η x*v j x+
          (chartDirectional (endUnitAxis j) η x*v i x+
            chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x*u x))=
          η x*(A x i j*w i j x)+(A x i j*chartDirectional (endUnitAxis i) η x*v j x)+
          (A x i j*chartDirectional (endUnitAxis j) η x*v i x)+
          u x*(A x i j*chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x) := by ring
    simp_rw [e,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [crossed]
    change η x*actualNewtonMatrixContraction A (fun y i j=>w i j y) x+_+_+_=_
    rw [eq]
    ring
  have tr : (∑ i : Ix3,∑ j : Ix3,(1:Matrix Ix3 Ix3 ℝ) i j*K x i j)=∑ i : Ix3,K x i i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right (Ne.symm hj)
    · simp
  have b : actualNewtonMatrixContraction (actualGraphCutSchauderB χ A) K x=
      (∑ i : Ix3,K x i i)-actualNewtonMatrixContraction A K x := by
    unfold actualNewtonMatrixContraction actualGraphCutSchauderB
    rcases hχ with h|h
    · simp only [h,one_mul,sub_mul,Finset.sum_sub_distrib,tr]
    · have zero : ∀ i j,K x i j=0 := h
      simp only [zero,mul_zero,Finset.sum_const_zero,sub_zero]
  rw [b,d]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_cutoff_Schauder_equation
