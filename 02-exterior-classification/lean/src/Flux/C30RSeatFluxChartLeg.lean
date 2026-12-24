import _native_ldh_flux_15.C30RSeatFluxPullback
import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem geometric_leg_is_the_own_triad_column (h:SpatialCov2) (x:SpaceModel) (i:Ix3):
    nativePhysicalLeg h x i=WithLp.toLp 2 (fun j=>actualSpinFrame (h x) j i) := by
  apply PiLp.ext
  intro k
  change (∑ j:Ix3,(actualSpinFrame (h x) j i) • endUnitAxis j) k=actualSpinFrame (h x) k i
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases k <;> simp [endUnitAxis,PiLp.add_apply,PiLp.smul_apply]

theorem original_spatial_inclusion_maps_all_native_legs_to_the_actual_normal_tetrad
    (h:SpatialCov2) (x:SpaceModel) (G:Cov2) (y:SpaceTimeModel)
    (metric:h x=restMassPhysicalSpatialBlock G y) (i:Ix3):
    restSpatialToSpaceTime (nativePhysicalLeg h x i)=
      WithLp.toLp 2 ((knActualNativeHorizontalSpinTetrad G y) *ᵥ frameUnit i.succ) := by
  rw [geometric_leg_is_the_own_triad_column,metric]
  have col (Q:FourMatrix):Q *ᵥ frameUnit i.succ=fun k=>Q k i.succ:=by
    funext k;simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
  rw [col]
  rfl

#print axioms original_spatial_inclusion_maps_all_native_legs_to_the_actual_normal_tetrad
end
end EMClassification.Tod3.C30RSeatFlux