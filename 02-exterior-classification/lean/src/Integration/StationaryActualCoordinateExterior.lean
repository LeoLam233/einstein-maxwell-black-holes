import integration_tod3.StationaryActualCoordinateConnection

/-! Exterior derivative of the actual nonlinear pullback of a
real two-form. No hypothesis that the Jacobian is constant;
the true Hessian terms cancel by alternation. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def coordinatePullThree (J : Mat) (B : Ix4→Ix4→Ix4→ℝ) (i j k : Ix4) : ℝ :=
  ∑ a,∑ b,∑ c,J a i*J b j*J c k*B a b c

theorem actual_coordinatePullThree_cycle (J : Mat) (B : Ix4→Ix4→Ix4→ℝ) (i j k : Ix4) :
    coordinatePullThree J (fun a b c=>B b c a) i j k=coordinatePullThree J B j k i := by
  unfold coordinatePullThree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_coordinatePullThree_add (J : Mat) (A B : Ix4→Ix4→Ix4→ℝ) (i j k : Ix4) :
    coordinatePullThree J (fun a b c=>A a b c+B a b c) i j k=
      coordinatePullThree J A i j k+coordinatePullThree J B i j k := by
  simp only [coordinatePullThree,mul_add,Finset.sum_add_distrib]

theorem actual_matrixChartPartial_coordinatePull
    (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (i : Ix4)
    (hf : ContDiffAt ℝ 2 f x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) (f x)) :
    let J := actualChartJacobian f x
    let U := matrixChartPartial (actualChartJacobian f) x i
    matrixChartPartial (actualCoordinatePull f B) x i=
      U.transpose*B (f x)*J+
        J.transpose*(∑ a,J a i • matrixChartPartial B (f x) a)*J+
        J.transpose*B (f x)*U := by
  let J := actualChartJacobian f
  let G := fun y=>B (f y)
  let U := matrixChartPartial J x i
  have fd := hf.differentiableAt (by decide)
  have jD (a b : Ix4) : DifferentiableAt ℝ (fun y=>J y a b) x := actual_chartJacobian_slot_C2 f x hf a b
  have gD (a b : Ix4) : DifferentiableAt ℝ (fun y=>G y a b) x := (hB a b).comp x fd
  have eq : matrixChartPartial G x i=∑ a,J x a i • matrixChartPartial B (f x) a :=
    actual_matrixChartPartial_comp B f x i fd hB
  change matrixChartPartial (fun y=>(J y).transpose*G y*J y) x i=_
  rw [actual_matrixChartPartial_mul (fun y=>(J y).transpose*G y) J x i
    (actual_matrixChartDiff_mul _ _ x (fun a b=>jD b a) gD) jD,
    actual_matrixChartPartial_mul (fun y=>(J y).transpose) G x i (fun a b=>jD b a) gD,
    actual_matrixChartPartial_transpose J x i,eq]
  noncomm_ring

theorem actual_three_pull_chartPartial_read
    (B : Cov2) (y : SpaceTimeModel) (J : Mat) (i j k : Ix4) :
    (J.transpose*(∑ a,J a i • matrixChartPartial B y a)*J) j k=
      coordinatePullThree J (fun a b c=>chartPartial (fun z=>B z b c) y a) i j k := by
  have S : J.transpose*(∑ a,J a i • matrixChartPartial B y a)*J=
      ∑ a,J a i • (J.transpose*matrixChartPartial B y a*J) := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc]
  rw [S]
  unfold coordinatePullThree
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    matrixChartPartial,Matrix.of_apply]
  apply Finset.sum_congr rfl; intro a _
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  ring

theorem actual_coordinate_exteriorDerivative_pull
    (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) (f x))
    (alt : (B (f x)).transpose= -B (f x)) (i j k : Ix4) :
    exteriorDerivative (actualCoordinatePull f B) x i j k=
      coordinatePullThree (actualChartJacobian f x) (exteriorDerivative B (f x)) i j k := by
  let J := actualChartJacobian f x
  let U := matrixChartPartial (actualChartJacobian f) x
  let B₀ := B (f x)
  let L : Ix4→Ix4→Ix4→ℝ := fun d a b=>(J.transpose*B₀*U d) a b
  let Q : Ix4→Ix4→Ix4→ℝ := fun d a b=>
    coordinatePullThree J (fun k c m=>chartPartial (fun z=>B z c m) (f x) k) d a b
  have e (d : Ix4) : (U d).transpose*B₀*J= -(J.transpose*B₀*U d).transpose := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    change (U d).transpose*B₀*J= -((U d).transpose*((B (f x)).transpose*J))
    rw [alt]
    noncomm_ring
  have Lsym (d a b : Ix4) : L d a b=L b a d := by
    unfold L
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro c _
    exact congrArg (fun t : ℝ=>(∑ j, J.transpose a j * B₀ j c)*t) (actual_chartJacobian_hessian_symmetric f x hf c d b)
  have dB (d a b : Ix4) : chartPartial (fun y=>actualCoordinatePull f B y a b) x d=
      -L d b a+Q d a b+L d a b := by
    have read := congrArg (fun M : Mat=>M a b) (actual_matrixChartPartial_coordinatePull B f x d hf hB)
    change chartPartial (fun y=>actualCoordinatePull f B y a b) x d=
      ((U d).transpose*B₀*J+J.transpose*(∑ z,J z d • matrixChartPartial B (f x) z)*J+
        J.transpose*B₀*U d) a b at read
    rw [read,e d]
    simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.transpose_apply,actual_three_pull_chartPartial_read,Q,L]
  let P : Ix4→Ix4→Ix4→ℝ := fun a b c=>chartPartial (fun y=>B y b c) (f x) a
  change chartPartial (fun y=>actualCoordinatePull f B y j k) x i+
      chartPartial (fun y=>actualCoordinatePull f B y k i) x j+
      chartPartial (fun y=>actualCoordinatePull f B y i j) x k=
    coordinatePullThree J (fun a b c=>P a b c+P b c a+P c a b) i j k
  rw [dB,dB,dB,actual_coordinatePullThree_add,actual_coordinatePullThree_add]
  rw [actual_coordinatePullThree_cycle J P i j k]
  have last : coordinatePullThree J (fun a b c=>P c a b) i j k=Q k i j := by
    rw [actual_coordinatePullThree_cycle J (fun a b c=>P b c a) i j k,
      actual_coordinatePullThree_cycle J P j k i]
  rw [last,Lsym i k j,Lsym i j k,Lsym j i k]
  ring

#print axioms actual_matrixChartPartial_coordinatePull
#print axioms actual_coordinate_exteriorDerivative_pull
end
end EMClassification.Tod3.ChartCovariance

