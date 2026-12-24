import C30RTod5ARealCartesianStationaryRechartPaysTheExactWeakScalarOfItsSameOldGraphAndItsOwnReferenceGramR4
import C30RTod5TheActualPureOuterCapHasExactlyZeroShiftInEveryStationaryChartOfItsSamePhysicalDoubleR6

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform Tod3.SpinClifford
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- The closed flat endpoint of the installed annulus, not just the
open pure cap beyond it, has no native time-space mixing. -/
theorem c30rTod5_a_time_preserving_nonsingular_stationary_rechart_cannot_hide_any_native_shift_at_the_actual_static_outer_edge
    (G H:Matrix Ix4 Ix4 ℝ)(J:Matrix Ix3 Ix3 ℝ)(Ju:IsUnit J.det)
    (eq:G=(actualFillingStationaryBlock J).transpose*H*actualFillingStationaryBlock J)
    (flat:∀i:Ix3,G i.succ 0=0):
    ∀i:Ix3,H i.succ 0=0:=by
  let E:=actualFillingStationaryBlock J
  let L:=actualFillingStationaryBlock (J⁻¹)
  have EL:E*L=1:=by
    dsimp only [E,L]
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ Ju,actualFilling_stationary_block_one]
  have pull:H=L.transpose*G*L:=by
    symm
    calc
      L.transpose*G*L=L.transpose*(E.transpose*H*E)*L:=by rw [eq]
      _=(E*L).transpose*H*(E*L):=by rw [Matrix.transpose_mul];noncomm_ring
      _=H:=by rw [EL,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  intro i
  rw [pull,Matrix.mul_apply,Fin.sum_univ_succ]
  have zero:(L.transpose*G) i.succ 0=0:=by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [L, actualFillingStationaryBlock,flat]
  simp [L,actualFillingStationaryBlock,zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_time_preserving_nonsingular_stationary_rechart_cannot_hide_any_native_shift_at_the_actual_static_outer_edge
