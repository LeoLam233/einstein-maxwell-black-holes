import NULL_AREA_PROJECTED_BEAM_EUCLID_WEIGHT_R3
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nullArea_matrix_det_contDiffAt {n : WithTop ℕ∞}
    (A : E → Matrix ι ι ℝ) {x : E}
    (hA : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) :
    ContDiffAt ℝ n (fun y => (A y).det) x := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  classical
  let f := fun σ : Equiv.Perm ι => fun y => (↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, A y (σ i) i
  have hf (σ : Equiv.Perm ι) : ContDiffAt ℝ n (f σ) x := by
    have H (s : Finset ι) : ContDiffAt ℝ n (fun y => ∏ i ∈ s, A y (σ i) i) x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (hA (σ i) i).mul ih
    exact contDiffAt_const.mul (H Finset.univ)
  have hsum (s : Finset (Equiv.Perm ι)) : ContDiffAt ℝ n (fun y => ∑ σ ∈ s, f σ y) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  exact hsum Finset.univ

/-- The signed projected determinant itself is C¹ wherever the
original local beam is C². The absolute value is applied only after
this smooth computation, including at focal zeros. -/
theorem nullArea_projectedDet_contDiffAt
    {F : SpaceModel → SpaceModel} {x : SpaceModel} (hF : ContDiffAt ℝ (1+1) F x) :
    ContDiffAt ℝ 1 (fun y => (fderiv ℝ F y).det) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := fun y => LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ F y).toLinearMap
  have he : (fun y => (fderiv ℝ F y).det) = fun y => (A y).det := by
    funext y
    exact (LinearMap.det_toMatrix b.toBasis (fderiv ℝ F y).toLinearMap).symm
  rw [he]
  apply nullArea_matrix_det_contDiffAt A
  intro i j
  let X : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hc : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y (b j)) x :=
    hF.fderiv_right_succ.clm_apply contDiffAt_const
  have hRead : (fun y => A y i j) = (fun y => X (fderiv ℝ F y (b j))) := by
    funext y
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hRead]
  exact X.contDiff.contDiffAt.comp x hc

end
end EMClassification
#print axioms EMClassification.nullArea_matrix_det_contDiffAt
#print axioms EMClassification.nullArea_projectedDet_contDiffAt
