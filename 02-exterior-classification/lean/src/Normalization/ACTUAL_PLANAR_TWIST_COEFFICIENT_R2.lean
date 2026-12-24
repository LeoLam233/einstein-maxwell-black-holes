import TOD2_NORM_TRANSVERSE_ACTUAL_GRAM_ROOT_R3
import Mathlib.Tactic.FinCases

/-! C in the planar twist equation is the true similarity
of the standard quarter turn by the selected Gram basis.
Its square is the same scalar used in the D multiplier. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2750000

def normPhysicalPlanarQuarterTurn : TransverseMatrix := !![0,-1;1,0]

theorem norm_physical_planar_quarter_turn_square :
    normPhysicalPlanarQuarterTurn*normPhysicalPlanarQuarterTurn=-(1:TransverseMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normPhysicalPlanarQuarterTurn,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def normActualPlanarTwistC (β N : ℝ) (M V : TransverseMatrix) : TransverseMatrix :=
  (β/N) • (V*normPhysicalPlanarQuarterTurn*M)

def normActualPlanarTwistEll (N : ℝ) (V : TransverseMatrix) (d : Fin 2→ℝ) : Fin 2→ℝ :=
  fun i=>N⁻¹*((V*normPhysicalPlanarQuarterTurn) *ᵥ d) i

theorem norm_actual_planar_twist_coefficient_true_square
    (β N : ℝ) (M V : TransverseMatrix) (inv₁ : V*M=1) (inv₂ : M*V=1) :
    normActualPlanarTwistC β N M V*normActualPlanarTwistC β N M V=
      -((β/N)^2) • (1:TransverseMatrix) := by
  unfold normActualPlanarTwistC
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sq]
  have mul :
      V*normPhysicalPlanarQuarterTurn*M*(V*normPhysicalPlanarQuarterTurn*M)=
        V*(normPhysicalPlanarQuarterTurn*(M*V)*normPhysicalPlanarQuarterTurn)*M := by
    simp only [Matrix.mul_assoc]
  rw [mul,inv₂,Matrix.mul_one,norm_physical_planar_quarter_turn_square]
  simp only [Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,inv₁,smul_neg,neg_smul]

theorem norm_actual_planar_twist_selected_Gram_square
    (β N a b c : ℝ) (ha : 0<a) (hc : 0<c) (hd : 0<a*c-b^2) :
    let M := normTransverseGramInverseRoot a b c
    let V := normTransverseGramRoot a b c
    let C := normActualPlanarTwistC β N M V
    C*C= -((β/N)^2) • (1:TransverseMatrix) := by
  intro M V C
  have root := norm_transverse_gram_root_actual_inverse a b c ha hc hd
  exact norm_actual_planar_twist_coefficient_true_square β N M V root.2.2.1 root.2.1

end
end EMClassification
#print axioms EMClassification.norm_physical_planar_quarter_turn_square
#print axioms EMClassification.norm_actual_planar_twist_coefficient_true_square
#print axioms EMClassification.norm_actual_planar_twist_selected_Gram_square
