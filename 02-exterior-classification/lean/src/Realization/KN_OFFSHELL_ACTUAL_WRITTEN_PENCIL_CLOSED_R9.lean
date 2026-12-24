import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_POTENTIAL_FIRST_JET_R9
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_U_SMOOTH_R7
import TOD2_REALIZATION_KN_ORIGINAL_WRITTEN_EXACT_FORM_IS_CLOSED_R2
import integration_tod3.StationaryActualErnstPrimitiveBox

/-! The original written complex pencil is constructed from its own
physical one-form, closed in the actual chart and contracting with
the actual stationary field to dU. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def actualKNWrittenPencil (a:ℝ) (x:SpaceTimeModel) : Two :=
  dOne (dChartOne (knWrittenPotential a) x)

theorem kn_actual_written_potential_is_smooth
    (a:ℝ) (x:SpaceTimeModel) (r0:0<axisRead 1 x) (i:Ix) :
    ContDiffAt ℝ ∞ (fun y=>knWrittenPotential a y i) x := by
  have U := kn_actual_written_U_smooth_positive_radius a x r0
  have W : ContDiff ℝ ∞ knWrittenAngularX := knWrittenAngularX.contDiff
  have Q : ContDiff ℝ ∞ (knWrittenEta a i) := by
    unfold knWrittenEta
    exact contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub (W.pow 2))).mul contDiff_const)
  unfold knWrittenPotential
  exact (U.neg.mul Q.contDiffAt).sub ((contDiffAt_const.mul W.contDiffAt).mul contDiffAt_const)

theorem kn_actual_written_pencil_is_closed_and_alternating
    (a:ℝ) (x:SpaceTimeModel) (r0:0<axisRead 1 x) :
    dTwo (dChartTwo (actualKNWrittenPencil a) x)=0 ∧
    skew (actualKNWrittenPencil a x) := by
  refine ⟨actual_written_exterior_of_actual_one_is_closed (knWrittenPotential a) x
    (fun i=>(kn_actual_written_potential_is_smooth a x r0 i).of_le (by decide)),?_⟩
  intro i j
  unfold actualKNWrittenPencil dOne
  ring

theorem kn_actual_written_pencil_contraction_is_original_dU
    (a:ℝ) (x:SpaceTimeModel) (r0:0<axisRead 1 x) :
    iTwo (realToComplexSlot stationTime) (actualKNWrittenPencil a x)=
      chartPotentialOne (knWrittenComplexU a) x := by
  funext j
  have E : dSlot (fun y=>knWrittenPotential a y j) x 0=0 := by
    rw [kn_actual_written_potential_first_jet a x r0]
    simp [knCot]
  have A : dSlot (fun y=>knWrittenPotential a y 0) x j=
      (knWrittenComplexU a x)^2*(knCot 1 j-Complex.I*(a:ℂ)*knCot 2 j) := by
    rw [kn_actual_written_potential_first_jet a x r0]
    simp [knCot,knWrittenEta]
  have U := (kn_actual_written_Complex_U_dSlot a x r0 j).2
  have select : iTwo (realToComplexSlot stationTime) (actualKNWrittenPencil a x) j=
      actualKNWrittenPencil a x 0 j := by
    simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
  rw [select]
  unfold actualKNWrittenPencil dOne dChartOne chartPotentialOne
  rw [E,A,U]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_potential_is_smooth
#print axioms EMClassification.KNConverse.kn_actual_written_pencil_is_closed_and_alternating
#print axioms EMClassification.KNConverse.kn_actual_written_pencil_contraction_is_original_dU
