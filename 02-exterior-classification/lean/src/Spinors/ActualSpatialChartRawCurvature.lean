import integration_tod3.SpinActualSpatialChartConnection

/-! Differential of the true pulled connection before its frame
change. Its antisymmetrized Hessian term cancels exactly. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Set Filter SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_matrixChartPartial_smul
    (b : SpaceModel→ℝ) (M : SpaceModel→Mat) (x : SpaceModel) (d : Ix3)
    (hb : DifferentiableAt ℝ b x) (hM : ∀ i j,DifferentiableAt ℝ (fun y=>M y i j) x) :
    matrixChartPartial (fun y=>b y • M y) x d=
      normCutSpatialPartial b x d • M x+b x • matrixChartPartial M x d := by
  ext i j
  exact actual_written_partial_mul b (fun y=>M y i j) x d hb (hM i j)

theorem actual_matrixChartPartial_finite_sum
    (A : Ix3→SpaceModel→Mat) (x : SpaceModel) (d : Ix3)
    (hA : ∀ a i j,DifferentiableAt ℝ (fun y=>A a y i j) x) :
    matrixChartPartial (fun y=>∑ k,A k y) x d=∑ k,matrixChartPartial (A k) x d := by
  ext i j
  simp only [matrixChartPartial,Matrix.of_apply,Matrix.sum_apply]
  exact actual_partial_fun_sum (fun k y=>A k y i j) x d (fun k=>hA k i j)

theorem actual_oldConnectionInNewDirections_diff
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (i : Ix3) (hf : ContDiffAt ℝ 2 f x)
    (old : ∀ a b c,DifferentiableAt ℝ (fun y=>connectionSlots g y a b c) (f x))
    (b c : Ix3) : DifferentiableAt ℝ (fun y=>oldConnectionInNewDirections f g y i b c) x := by
  have H := hf.differentiableAt (by decide)
  unfold oldConnectionInNewDirections
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact DifferentiableAt.fun_sum (fun a (_ : a∈Finset.univ)=>
    (actual_chartJacobian_slot_C2 f x hf a i).mul ((old a b c).comp x H))

theorem actual_normCutSpatialPartial_oldConnection_newDirections
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (i j : Ix3) (hf : ContDiffAt ℝ 2 f x)
    (hG : ∀ a b c,DifferentiableAt ℝ (fun y=>connectionSlots g y a b c) (f x)) :
    let J := actualChartJacobian f x
    matrixChartPartial (fun y=>oldConnectionInNewDirections f g y j) x i=
      (∑ a,matrixChartPartial (actualChartJacobian f) x i a j • connectionSlots g (f x) a)+
      ∑ a,∑ b,(J a i*J b j) • matrixChartPartial (fun y=>connectionSlots g y b) (f x) a := by
  let J := actualChartJacobian f
  let C := fun a y=>connectionSlots g (f y) a
  have fd := hf.differentiableAt (by decide)
  have deriv (a b c : Ix3) : DifferentiableAt ℝ (fun y=>C a y b c) x := (hG a b c).comp x fd
  have B (a : Ix3) :
      matrixChartPartial (fun y=>J y a j • C a y) x i=
        matrixChartPartial J x i a j • C a x+
          J x a j • (∑ b,J x b i • matrixChartPartial (fun y=>connectionSlots g y a) (f x) b) := by
    rw [actual_matrixChartPartial_smul (fun y=>J y a j) (C a) x i
      (actual_chartJacobian_slot_C2 f x hf a j) (deriv a)]
    have eq : matrixChartPartial (C a) x i=
      ∑ b,J x b i • matrixChartPartial (fun y=>connectionSlots g y a) (f x) b :=
      actual_matrixChartPartial_comp (fun y=>connectionSlots g y a) f x i fd (hG a)
    rw [eq]
    rfl
  change matrixChartPartial (fun y=>∑ a,J y a j • C a y) x i=_
  have E := actual_matrixChartPartial_finite_sum (fun a y=>J y a j • C a y) x i
    (fun a b c=>(actual_chartJacobian_slot_C2 f x hf a j).mul (deriv a b c))
  rw [E]
  simp only [B,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [mul_comm]

theorem actual_oldConnection_antisym_and_commutator
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (i j : Ix3) (hf : ContDiffAt ℝ 2 f x)
    (hG : ∀ a b c,DifferentiableAt ℝ (fun y=>connectionSlots g y a b c) (f x)) :
    let J := actualChartJacobian f x
    let C := oldConnectionInNewDirections f g x
    matrixChartPartial (fun y=>oldConnectionInNewDirections f g y j) x i-
      matrixChartPartial (fun y=>oldConnectionInNewDirections f g y i) x j+
      C i*C j-C j*C i=
      ∑ a,∑ b,(J a i*J b j) • actualCurvatureSlots g (f x) a b := by
  let J := actualChartJacobian f x
  let A := fun a=>connectionSlots g (f x) a
  let P := fun a b=>matrixChartPartial (fun y=>connectionSlots g y b) (f x) a
  let M := fun i j (Z : Ix3→Ix3→Mat)=>∑ a,∑ b,(J a i*J b j) • Z a b
  let C := oldConnectionInNewDirections f g x
  let T := fun i j=>∑ a,matrixChartPartial (actualChartJacobian f) x i a j • A a
  have e₁ : matrixChartPartial (fun y=>oldConnectionInNewDirections f g y j) x i=T i j+M i j P :=
    actual_normCutSpatialPartial_oldConnection_newDirections g f x i j hf hG
  have e₂ : matrixChartPartial (fun y=>oldConnectionInNewDirections f g y i) x j=T j i+M j i P :=
    actual_normCutSpatialPartial_oldConnection_newDirections g f x j i hf hG
  have t : T i j=T j i := by
    apply Finset.sum_congr rfl; intro a _
    rw [actual_chartJacobian_hessian_symmetric f x hf a i j]
  have pm (i j : Ix3) : C i*C j=M i j (fun a b=>A a*A b) := by
    unfold C oldConnectionInNewDirections M A J
    simp only [Matrix.mul_sum,Matrix.sum_mul,smul_mul_assoc,mul_smul_comm]
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [mul_comm]
  have sw (Z : Ix3→Ix3→Mat) : M j i Z=M i j (fun a b=>Z b a) := by
    unfold M
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [mul_comm]
  have R (a b : Ix3) : actualCurvatureSlots g (f x) a b=P a b-P b a+A a*A b-A b*A a := by
    simp only [actualCurvatureSlots,matrixChartPartial,P,A]
    congr 2
  change matrixChartPartial (fun y=>oldConnectionInNewDirections f g y j) x i-
    matrixChartPartial (fun y=>oldConnectionInNewDirections f g y i) x j+
    C i*C j-C j*C i=M i j (actualCurvatureSlots g (f x))
  rw [e₁,e₂,t,pm i j,pm j i,sw P,sw (fun a b=>A a*A b)]
  have distribute : M i j (actualCurvatureSlots g (f x))=
      M i j P-M i j (fun a b=>P b a)+M i j (fun a b=>A a*A b)-M i j (fun a b=>A b*A a) := by
    unfold M
    simp only [R,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [distribute]
  abel

#print axioms actual_normCutSpatialPartial_oldConnection_newDirections
#print axioms actual_oldConnection_antisym_and_commutator
end
end EMClassification.Tod3.SpatialChartCovariance