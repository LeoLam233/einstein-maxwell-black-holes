import integration_tod3.SpinActualNativeCayleyLift

/-! The actual orthogonal frame rotation R has an explicit positive
spin lift on the chart R+I invertible. The transform is solved in
genuine matrices, so it applies to the same oriented frame overlap
with no local spin-lift premise. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def actualSpinCayleyReadMatrix (R : SpinRealMatrix) : SpinRealMatrix :=
  (R-1)*(R+1)⁻¹

def actualSpinCayleyReadAxis (R : SpinRealMatrix) : Tangent :=
  let S := actualSpinCayleyReadMatrix R
  ![S 2 1,S 0 2,S 1 0]

theorem actual_spin_Cayley_read_is_skew (R : SpinRealMatrix) (O : R.transpose*R=1)
    (U : IsUnit (R+1).det) :
    (actualSpinCayleyReadMatrix R).transpose+actualSpinCayleyReadMatrix R=0 := by
  let T : SpinRealMatrix := R+1
  let S := actualSpinCayleyReadMatrix R
  have E : S*T=R-1 := by
    change ((R-1)*T⁻¹)*T=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ U,Matrix.mul_one]
  have K : T.transpose*(S+S.transpose)*T=0 := by
    calc
      _=T.transpose*(S*T)+(S*T).transpose*T := by
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.transpose_mul,Matrix.mul_assoc]
      _=T.transpose*(R-1)+(R-1).transpose*T := by rw [E]
      _=0 := by
        unfold T
        simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_one,
          Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,O]
        abel
  have T' : IsUnit T.transpose.det := by rw [Matrix.det_transpose]; exact U
  have Z : S+S.transpose=0 := by
    calc
      _=(T.transpose⁻¹*T.transpose)*(S+S.transpose)*(T*T⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ T',Matrix.mul_nonsing_inv _ U,Matrix.one_mul,Matrix.mul_one]
      _=T.transpose⁻¹*(T.transpose*(S+S.transpose)*T)*T⁻¹ := by simp only [Matrix.mul_assoc]
      _=0 := by rw [K,Matrix.mul_zero,Matrix.zero_mul]
  change S.transpose+S=0
  rw [add_comm,Z]

theorem actual_spin_Cayley_read_true_physical_overlap
    (R : SpinRealMatrix) (O : R.transpose*R=1) (U : IsUnit (R+1).det) :
    let q := actualSpinCayleyLift (actualSpinCayleyReadAxis R)
    nativeSpinQNorm q=1 ∧ nativeSpinQMatrix q=R := by
  dsimp only
  let T : SpinRealMatrix := R+1
  let S := actualSpinCayleyReadMatrix R
  let v := actualSpinCayleyReadAxis R
  let q := actualSpinCayleyLift v
  have E : S*T=R-1 := by
    change ((R-1)*T⁻¹)*T=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ U,Matrix.mul_one]
  have K : actualSpinCrossMatrix v=S :=
    actual_spin_cross_matrix_reads_skew S (actual_spin_Cayley_read_is_skew R O U)
  have N : ((1:SpinRealMatrix)-S)*T=(2:ℝ) • (1:SpinRealMatrix) := by
    rw [Matrix.sub_mul,Matrix.one_mul,E]
    ext a b
    change (R a b+(1:SpinRealMatrix) a b)-(R a b-(1:SpinRealMatrix) a b)=(2:ℝ)*(1:SpinRealMatrix) a b
    ring
  have Y : ((1:SpinRealMatrix)+S)*T=(2:ℝ) • R := by
    rw [Matrix.add_mul,Matrix.one_mul,E]
    ext a b
    change R a b+(1:SpinRealMatrix) a b+(R a b-(1:SpinRealMatrix) a b)=(2:ℝ)*R a b
    ring
  have H := actual_spin_Cayley_rotation_product v
  rw [K] at H
  have Eq : (2:ℝ) • nativeSpinQMatrix q=(2:ℝ) • R := by
    calc
      _=nativeSpinQMatrix q*((2:ℝ) • (1:SpinRealMatrix)) := by rw [Matrix.mul_smul,Matrix.mul_one]
      _=nativeSpinQMatrix q*(((1:SpinRealMatrix)-S)*T) := by rw [N]
      _=(nativeSpinQMatrix q*((1:SpinRealMatrix)-S))*T := (Matrix.mul_assoc _ _ _).symm
      _=((1:SpinRealMatrix)+S)*T := by rw [show nativeSpinQMatrix q*(1-S)=1+S from H]
      _=_ := Y
  refine ⟨actual_spin_Cayley_unit v,?_⟩
  ext a b
  have A := congrArg (fun T : SpinRealMatrix=>T a b) Eq
  change (2:ℝ)*nativeSpinQMatrix q a b=2*R a b at A
  linarith only [A]

#print axioms actual_spin_Cayley_read_is_skew
#print axioms actual_spin_Cayley_read_true_physical_overlap
end
end EMClassification.Tod3.SpinClifford
