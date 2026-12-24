import C30RSeatSpin.OriginalPhysicalTheSameSignedFaradayAndKomarRoomProducesItsLiteralPhaseAndBothADMCorrectedInputsR4

/-! The actual four rotated/corrected inputs at the finite seam are a
literal linear combination of the very same ordered four raw fields.
A true normal-screen zero or skew symmetry survives this one phase
and one ADM-clock normalization, without a second field or hand. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Matrix Tod4 SpinClifford RestHarmonic ChartCovariance Recovery
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

def actualFiniteSignedPhaseCorrectionCoefficient
    (α θ e b : ℝ) : Ix4→Ix4→ℝ :=
  ![![Real.cos θ,-Real.sin θ,0,0],![Real.sin θ,Real.cos θ,0,0],
    ![-(2*α*e),-(2*α*b),α,0],![2*α*b,-(2*α*e),0,α]]

theorem the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms
    (F : Ix4→ChartBilinear) (α θ e b : ℝ) (i : Ix4) (a c : SpaceTimeModel) :
    actualFiniteSignedPhaseAndADMCorrectedInputs F α θ e b i a c =
      ∑ j:Ix4,actualFiniteSignedPhaseCorrectionCoefficient α θ e b i j*F j a c := by
  fin_cases i <;>
    simp [actualFiniteSignedPhaseAndADMCorrectedInputs,actualFiniteSignedPhaseCorrectionCoefficient,
      Fin.sum_univ_four,_root_.smul_apply,_root_.sub_apply,_root_.add_apply,smul_eq_mul] <;> ring

theorem every_actual_linear_read_of_the_same_finite_Dirac_corrected_fields_uses_only_its_original_four_raw_rows
    (F : Ix4→ChartBilinear) (α θ e b : ℝ) (d : Ix4→ℝ) (a c : SpaceTimeModel) :
    (∑ i:Ix4,d i * actualFiniteSignedPhaseAndADMCorrectedInputs F α θ e b i a c)=
      ∑ j:Ix4,(∑ i:Ix4,d i*actualFiniteSignedPhaseCorrectionCoefficient α θ e b i j)*F j a c := by
  simp_rw [the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem the_same_original_alternating_four_raw_slots_remain_alternating_in_their_true_phase_and_clock
    (F : Ix4→ChartBilinear) (α θ e b : ℝ)
    (alt : ∀j a c,F j a c= -F j c a) (i : Ix4) (a c : SpaceTimeModel) :
    actualFiniteSignedPhaseAndADMCorrectedInputs F α θ e b i a c=
      -actualFiniteSignedPhaseAndADMCorrectedInputs F α θ e b i c a := by
  rw [the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms,
    the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [alt j a c,mul_neg]

#print axioms the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms
#print axioms every_actual_linear_read_of_the_same_finite_Dirac_corrected_fields_uses_only_its_original_four_raw_rows
#print axioms the_same_original_alternating_four_raw_slots_remain_alternating_in_their_true_phase_and_clock
end
end EMClassification.Tod3.C30RSeatFlux
