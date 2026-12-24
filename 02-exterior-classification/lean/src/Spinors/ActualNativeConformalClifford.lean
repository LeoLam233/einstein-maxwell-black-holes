import integration_tod3.SpinActualNativeSpinCurrent

/-! Clifford contraction of the exact physical conformal connection
change. The coframe and frame are the same two inverse matrices, so
the three changes give the one surviving C(d log λ) term. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def nativeSpinConformalRotationDelta (V E : Tangent) : Tangent :=
  ![E 0*V 1-V 0*E 1,E 0*V 2-V 0*E 2,E 1*V 2-V 1*E 2]

theorem actual_native_spin_conformal_lift_contract
    (P F : SpinRealMatrix) (E : Tangent) (z : Spin) :
    (∑ k : Ix3,clV (fun a=>F k a) (writtenSpinConnection
      (nativeSpinConformalRotationDelta (fun a=>P a k) E) z))=
      ∑ i : Ix3,∑ j : Ix3,
        (((P*F) i j:ℝ):ℂ) • cl j (writtenSpinConnection
          (nativeSpinConformalRotationDelta (fun k=>(1:SpinRealMatrix) k i) E) z) := by
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [Finset.sum_apply,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero] <;>
    simp [nativeSpinConformalRotationDelta,writtenSpinConnection] <;>
    spin_components

theorem actual_native_spin_conformal_lift_contract_dual
    (P F : SpinRealMatrix) (E : Tangent) (z : Spin) (J : P*F=1) :
    (∑ k : Ix3,clV (fun a=>F k a) (writtenSpinConnection
      (nativeSpinConformalRotationDelta (fun a=>P a k) E) z))=clV E z := by
  rw [actual_native_spin_conformal_lift_contract P F E z,J]
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [Finset.sum_apply,Matrix.one_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,
      add_zero] <;>
    simp [nativeSpinConformalRotationDelta,writtenSpinConnection] <;>
    spin_components

theorem actual_native_spin_conformal_scalar_contract
    (F : SpinRealMatrix) (e : Tangent) (z : Spin) :
    (∑ k : Ix3,(e k:ℂ) • clV (fun a=>F k a) z)=clV (F.transpose.mulVec e) z := by
  have L : F.transpose.mulVec e=(fun a=>F 0 a*e 0+F 1 a*e 1+F 2 a*e 2) := by
    funext a
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero]
    change F 0 a*e 0+(F 1 a*e 1+F 2 a*e 2)=_
    ring
  rw [L]
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [Finset.sum_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    spin_components

#print axioms actual_native_spin_conformal_lift_contract_dual
#print axioms actual_native_spin_conformal_scalar_contract
end
end EMClassification.Tod3.SpinClifford
