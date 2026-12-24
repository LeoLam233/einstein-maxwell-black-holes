import integration_tod3.SpinActualParallelSpinNorm

/-! C30R L4835–42. The infinitesimal lift of the same oriented
orthonormal frame, in the actual 01,02,12 entries, intertwines
Clifford multiplication and preserves the full rotation bracket. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def actualRotationAction (a v : Tangent) : Tangent :=
  ![-a 0*v 1-a 1*v 2,a 0*v 0-a 2*v 2,a 1*v 0+a 2*v 1]

def actualRotationBracket (a b : Tangent) : Tangent :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

theorem actual_rotation_bracket (a b v : Tangent) :
    actualRotationAction a (actualRotationAction b v)-
      actualRotationAction b (actualRotationAction a v)=
        actualRotationAction (actualRotationBracket a b) v := by
  funext i
  fin_cases i <;>
    simp [actualRotationAction,actualRotationBracket] <;> ring

theorem actual_lift_clifford_commutator (a v : Tangent) (q : Spin) :
    writtenSpinConnection a (clV v q)-clV v (writtenSpinConnection a q)=
      clV (actualRotationAction a v) q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,actualRotationAction,Pi.sub_apply,Complex.sub_re,Complex.sub_im] <;>
    spin_components

theorem actual_lift_rotation_bracket (a b : Tangent) (q : Spin) :
    writtenSpinConnection a (writtenSpinConnection b q)-
      writtenSpinConnection b (writtenSpinConnection a q)=
        writtenSpinConnection (actualRotationBracket a b) q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,actualRotationBracket,Pi.sub_apply,Complex.sub_re,Complex.sub_im] <;>
    spin_components

theorem actual_lift_add_rotation (a b : Tangent) (q : Spin) :
    writtenSpinConnection (a+b) q=writtenSpinConnection a q+writtenSpinConnection b q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,Pi.add_apply] <;> spin_components

theorem actual_lift_sub_rotation (a b : Tangent) (q : Spin) :
    writtenSpinConnection (a-b) q=writtenSpinConnection a q-writtenSpinConnection b q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,Pi.sub_apply,Complex.sub_re,Complex.sub_im] <;> spin_components

theorem actual_lift_add_spin (a : Tangent) (q r : Spin) :
    writtenSpinConnection a (q+r)=writtenSpinConnection a q+writtenSpinConnection a r := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,Pi.add_apply] <;> spin_components

#print axioms actual_rotation_bracket
#print axioms actual_lift_clifford_commutator
#print axioms actual_lift_rotation_bracket
#print axioms actual_lift_add_rotation
#print axioms actual_lift_sub_rotation
#print axioms actual_lift_add_spin
end
end EMClassification.Tod3.SpinClifford
