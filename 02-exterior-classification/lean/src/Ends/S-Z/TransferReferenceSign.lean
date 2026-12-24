import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_SPACETIME_FRAME_OF_AN_EMBEDDED_SPACELIKE_SECTION_AND_THE_REAL_STATIONARY_PRODUCT_GIVE_THE_EXACT_SIGNED_JACOBIAN_OF_ITS_ORBIT_PROJECTION_EVEN_AT_CRITICAL_POINTS_R2
import Mathlib.Topology.Order.IntermediateValue
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section

/-- Exact transfer of the sign from the genuine time graph to its stationary
reference. At the graph subtract the time-row of the height, deform the
time back to zero through full spacetime frames, then insert the true
stationary vector in the first column. Past time and the stationary
parameter carry the same sign. Neither a sign nor a bound is required for
the derivative of the angular recut. -/
theorem the_true_positive_future_coorientation_of_the_physical_recut_pays_the_positive_oriented_jacobian_of_its_zero_time_reference_after_any_finite_material_height_and_the_same_past_time_reversal
    (h ζ:ℝ)(K:ℝ→SpaceTimeModel)(E:ℝ→SpaceModel→L[ℝ]SpaceTimeModel)
    (W T:SpaceTimeModel)(P V:SpaceModel→L[ℝ]SpaceTimeModel)
    (ℓ μ:SpaceTimeModel→L[ℝ]ℝ)(dh τ:SpaceModel→L[ℝ]ℝ)
    (J:SpaceModel→L[ℝ]SpaceModel)(weight:ℝ→ℝ)
    (observer:0<ℓ W)(side:0<ζ*ℓ (K h))(graph:Injective P)
    (kernel:∀v,ℓ (P v)=0)(slope:∀v,P v=dh v • K h+E h v)
    (temporal:0<μ (K 0))(stationary:μ T=ζ*μ (K 0))
    (rank:Injective (E 0))(cut:∀v,μ (E 0 v)=0)
    (projection:∀v,E 0 v=τ v • T + V (J v))
    (fromSection:0<weight h*(restMassActualSectionFrame W P).det)
    (target:0<weight 0*(restMassActualSectionFrame T V).det)
    (continuous:ContinuousOn (fun t:ℝ=>weight t*(restMassActualSectionFrame (K t) (E t)).det) (uIcc 0 h))
    (immersion:∀t∈uIcc 0 h,weight t*(restMassActualSectionFrame (K t) (E t)).det≠0):
    0<(actualSpatialTransferMatrix J).det:=by
  let D:=fun t:ℝ=>weight t*(restMassActualSectionFrame (K t) (E t)).det
  let I:=ContinuousLinearMap.id ℝ SpaceModel
  have idmat:actualSpatialTransferMatrix I=(1:SpinRealMatrix):=by
    ext i j;rw [actual_spatial_transfer_axis,Matrix.one_apply]
    change (endUnitAxis j) i=_;simp [endUnitAxis,eq_comm]
  have C:=(originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign W (K h) P (E h) ℓ dh I observer graph kernel slope).2.1
  rw [idmat,Matrix.det_one,mul_one] at C
  have anchor:0<ζ*D h:=by
    change 0<ζ*(weight h*(restMassActualSectionFrame (K h) (E h)).det)
    rw [←C]
    have pos:0<(ζ*ℓ (K h)/ℓ W)*(weight h*(restMassActualSectionFrame W P).det):=mul_pos (div_pos side observer) fromSection
    convert pos using 1 <;> ring
  have nonzero:ζ≠0:=by intro zero;rw [zero,zero_mul] at anchor;exact lt_irrefl _ anchor
  have out:0<ζ*D 0:=by
    by_contra no
    have low:ζ*D 0≤0:=le_of_not_gt no
    have all:ContinuousOn (fun t=>ζ*D t) (uIcc 0 h):=continuousOn_const.mul continuous
    have att:0∈(fun t=>ζ*D t) '' (uIcc 0 h):=by
      apply (isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc all)
      exact ⟨low,anchor.le⟩
    obtain ⟨t,mem,zero⟩:=att
    exact (immersion t mem) ((mul_eq_zero.mp zero).resolve_left nonzero)
  have D0:=(originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign (K 0) T (E 0) V μ τ J temporal rank cut projection).2.1
  rw [stationary,mul_div_cancel_right₀ _ temporal.ne'] at D0
  have final:0<(weight 0*(restMassActualSectionFrame T V).det)*(actualSpatialTransferMatrix J).det:=by
    calc
      (0:ℝ)<ζ*D 0:=out
      _=weight 0*(ζ*(restMassActualSectionFrame (K 0) (E 0)).det):=by dsimp only [D];ring
      _=(weight 0*(restMassActualSectionFrame T V).det)*(actualSpatialTransferMatrix J).det:=by rw [D0];ring
  exact (mul_pos_iff_of_pos_left target).mp final
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_positive_future_coorientation_of_the_physical_recut_pays_the_positive_oriented_jacobian_of_its_zero_time_reference_after_any_finite_material_height_and_the_same_past_time_reversal
