import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_COLLAR_FORWARD_OVERLAP_SMOOTH_R5
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_METRIC_PULL_R4
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY

/-! The genuine differential of the very same partial homeomorphism,
including all sphere directions at both poles, is the physical
Cartesian radial and clock shear. -/
namespace EMClassification.MPCenters
open Set Filter Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_collar_overlap_has_same_true_Cartesian_tangent
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let U:=knSignedOpenRadial (-δ) δ
    let X:=MPActualSignedCollar δ
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ∀x∈e.source,∀u:TVec x,
      let z:=knActualNativeOpenVelocity U x u
      let w:E:=mfderiv STModel STModel e x u
      (axisRead 0 w,normMPNativeSpatialProjection w)=
        P.mpActualPhysicalSingularClockShiftVelocity i ε x.2.1.val x.2.2.val z := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
  change ∀x∈e.source,∀u:TVec x,_
  intro x hx u z w
  let Y:=P.actualMPExteriorOpen
  let η:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)
  obtain ⟨c,C0,C,Cd⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
  let l:ℝ→Y:=e∘c
  let r:=fun s:ℝ=>(c s).2.1.val
  have r0 : 0<r 0 := by
    change 0<(c 0).2.1.val
    rw [C0]
    exact hx
  have eD : MDifferentiableAt STModel STModel e x :=
    ((P.mp_actual_native_signed_to_original_exterior_smoothOn i ε δ d n sep).contMDiffAt
      (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have D₀ : MDifferentiableAt STModel STModel e (c 0):=C0.symm ▸ eD
  have Dl : MDifferentiableAt RModel STModel l 0 := D₀.comp 0 C
  have row : (show E from mfderiv RModel STModel l 0 (1:ℝ))=w :=
    (mfderiv_comp_apply_of_eq (0:ℝ) eD C C0 (1:ℝ)).trans
      (congrArg (fun v:E=>mfderiv STModel STModel e x v) Cd)
  have In : ∀ᶠ s in 𝓝 (0:ℝ),c s∈e.source := by
    have Q:=C.continuousAt
    rw [ContinuousAt,C0] at Q
    exact Q.eventually (e.open_source.mem_nhds hx)
  have obs (a:Fin 5) : HasDerivAt (knGenuineProductObservations U a∘c)
      (knActualNativeObservable z.1.1 z.1.2 z.2 a) 0 := by
    have F : MDifferentiableAt STModel RModel (knGenuineProductObservations U a) (c 0) :=
      ((kn_actual_open_product_observations_smooth_in_same_atlas U a).contMDiffAt).mdifferentiableAt (by simp)
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve c
      (knGenuineProductObservations U a) C F).congr_deriv
    rw [C0]
    exact (congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U a) x v)) Cd).trans
      (kn_actual_full_open_velocity_reads_same_observations U x u a).symm
  have out (a:Ix4) : HasDerivAt (fun s:ℝ=>axisRead a (l s).val) (axisRead a w) 0 := by
    let Q:=fun y:Y=>axisRead a y.val
    have Rq : ContMDiff STModel RModel ∞ Q :=
      (axisRead a).contDiff.contMDiff.comp (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=Y))
    have F : MDifferentiableAt STModel RModel Q (l 0) := Rq.contMDiffAt.mdifferentiableAt (by simp)
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve l Q Dl F).congr_deriv
    change (show ℝ from mfderiv STModel RModel Q (l 0) (mfderiv RModel STModel l 0 (1:ℝ)))=_
    exact (congrArg (fun u:E=>(show ℝ from mfderiv STModel RModel Q (l 0) u)) row).trans
      (actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows Y (l 0) w a)
  have dr : HasDerivAt r z.1.2 0 := obs 1
  have dt : HasDerivAt (fun s:ℝ=>(c s).1) z.1.1 0 := obs 0
  have dη := (norm_MP_actual_shift_primitive_derivative (P.mass i) (P.actualMPRegularBase i) (r 0) r0).comp 0 dr
  have tC : HasDerivAt (fun s:ℝ=>axisRead 0 (l s).val)
      (P.mpActualPhysicalSingularClockShiftVelocity i ε x.2.1.val x.2.2.val z).1 0 := by
    have eq : (fun s:ℝ=>axisRead 0 (l s).val)=ᶠ[𝓝 0] (fun s:ℝ=>(c s).1-ε*η (r s)) := by
      apply In.mono
      intro s H
      have rd := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i ε δ d n sep (c s) H
      change axisRead 0 (e (c s)).val=_
      rw [rd,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).1]
    apply ((dt.sub (dη.const_mul ε)).congr_of_eventuallyEq eq).congr_deriv
    have rC : r 0=x.2.1.val := congrArg (fun y:X=>y.2.1.val) C0
    rw [rC]
    simp only [mpActualPhysicalSingularClockShiftVelocity,mul_assoc]
  have xC (j:Ix3) : HasDerivAt (fun s:ℝ=>axisRead j.succ (l s).val)
      ((P.mpActualPhysicalSingularClockShiftVelocity i ε x.2.1.val x.2.2.val z).2 j) 0 := by
    let N:=fun s:ℝ=>(c s).2.2.val j
    have dn : HasDerivAt N (z.2 j) 0 := obs j.succ.succ
    have eq : (fun s:ℝ=>axisRead j.succ (l s).val)=ᶠ[𝓝 0]
        (fun s:ℝ=>P.center i j+r s*N s) := by
      apply In.mono
      intro s H
      have rd := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i ε δ d n sep (c s) H
      change normMPNativeSpatialProjection (e (c s)).val j=_
      rw [rd,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2]
      rfl
    apply (((dr.mul dn).const_add (P.center i j)).congr_of_eventuallyEq eq).congr_deriv
    have hR : r 0=x.2.1.val := congrArg (fun y:X=>y.2.1.val) C0
    have hN : N 0=x.2.2.val j := congrArg (fun y:X=>y.2.2.val j) C0
    change z.1.2*N 0+r 0*z.2 j=z.1.2*x.2.2.val j+x.2.1.val*z.2 j
    rw [hR,hN]
  exact Prod.ext ((out 0).unique tC) (funext (fun j=>(out j.succ).unique (xC j)))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_collar_overlap_has_same_true_Cartesian_tangent
