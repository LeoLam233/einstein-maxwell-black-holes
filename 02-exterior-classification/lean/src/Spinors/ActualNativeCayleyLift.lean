import integration_tod3.SpinActualNativeQuaternionTransition

/-! An explicit positive local lift of the real Spin(3) rotation near
the identity. It is the actual Cayley construction, with no choice
of an abstract lift or branch sign. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped BigOperators
noncomputable section

def actualSpinCrossMatrix (v : Tangent) : SpinRealMatrix :=
  !![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]

def actualSpinCayleyRadius (v : Tangent) : ℝ := Real.sqrt (1+dot v v)

def actualSpinCayleyLift (v : Tangent) : NativeSpinQuaternion :=
  ((actualSpinCayleyRadius v)⁻¹,-(actualSpinCayleyRadius v)⁻¹ • v)

def actualSpinCayleyNumerator (v : Tangent) : SpinRealMatrix :=
  fun i j=>(1-dot v v)*(1:SpinRealMatrix) i j+2*v i*v j+2*actualSpinCrossMatrix v i j

theorem actual_spin_Cayley_radius_sq (v : Tangent) :
    0<actualSpinCayleyRadius v ∧ (actualSpinCayleyRadius v)^2=1+dot v v := by
  have P : 0<1+dot v v := by unfold dot; nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  exact ⟨Real.sqrt_pos.2 P,Real.sq_sqrt P.le⟩

theorem actual_spin_Cayley_unit (v : Tangent) :
    nativeSpinQNorm (actualSpinCayleyLift v)=1 := by
  let r := actualSpinCayleyRadius v
  have R := actual_spin_Cayley_radius_sq v
  have E : nativeSpinQNorm (actualSpinCayleyLift v)=(r⁻¹)^2*(1+dot v v) := by
    simp only [nativeSpinQNorm,actualSpinCayleyLift,dot,Pi.smul_apply,smul_eq_mul]
    dsimp only [r]
    ring
  rw [E,←R.2]
  change (r⁻¹)^2*r^2=1
  rw [←mul_pow,inv_mul_cancel₀ R.1.ne',one_pow]

theorem actual_spin_Cayley_rotation_numerator (v : Tangent) :
    nativeSpinQMatrix (actualSpinCayleyLift v)=
      ((actualSpinCayleyRadius v)⁻¹)^2 • actualSpinCayleyNumerator v := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [nativeSpinQMatrix,nativeSpinQRotate,actualSpinCayleyLift,actualSpinCayleyNumerator,
      actualSpinCrossMatrix,cross3,Matrix.one_apply,dot,Pi.smul_apply,smul_eq_mul] <;>
    ring

theorem actual_spin_Cayley_numerator_product (v : Tangent) :
    actualSpinCayleyNumerator v*((1:SpinRealMatrix)-actualSpinCrossMatrix v)=
      (1+dot v v) • ((1:SpinRealMatrix)+actualSpinCrossMatrix v) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [actualSpinCayleyNumerator,actualSpinCrossMatrix,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_succ,dot] <;> ring

theorem actual_spin_Cayley_rotation_product (v : Tangent) :
    nativeSpinQMatrix (actualSpinCayleyLift v)*((1:SpinRealMatrix)-actualSpinCrossMatrix v)=
      (1:SpinRealMatrix)+actualSpinCrossMatrix v := by
  have R := actual_spin_Cayley_radius_sq v
  rw [actual_spin_Cayley_rotation_numerator,Matrix.smul_mul,actual_spin_Cayley_numerator_product,
    smul_smul,←R.2,←mul_pow,inv_mul_cancel₀ R.1.ne',one_pow,one_smul]

theorem actual_spin_cross_matrix_reads_skew (S : SpinRealMatrix)
    (sk : S.transpose+S=0) :
    actualSpinCrossMatrix ![S 2 1,S 0 2,S 1 0]=S := by
  have eq (a b : Ix3) : S a b= -S b a := by
    have H := congrArg (fun P : SpinRealMatrix=>P b a) sk
    change S a b+S b a=0 at H
    linarith only [H]
  have z (a : Ix3) : S a a=0 := by linarith only [eq a a]
  ext a b
  fin_cases a <;> fin_cases b
  · exact (z 0).symm
  · exact (eq 0 1).symm
  · rfl
  · rfl
  · exact (z 1).symm
  · exact (eq 1 2).symm
  · exact (eq 2 0).symm
  · rfl
  · exact (z 2).symm

#print axioms actual_spin_Cayley_unit
#print axioms actual_spin_Cayley_rotation_product
#print axioms actual_spin_cross_matrix_reads_skew
end
end EMClassification.Tod3.SpinClifford
