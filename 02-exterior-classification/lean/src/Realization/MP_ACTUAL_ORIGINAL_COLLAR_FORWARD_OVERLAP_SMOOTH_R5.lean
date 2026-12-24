import TOD2_REALIZATION_MP_ACTUAL_SIGNED_EXTERIOR_TRANSITION_READS_NATIVE_BOTH_R2
import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP
import TOD2_REALIZATION_KN_ACTUAL_SMOOTH_HORIZON_CUT_AND_OPPOSITE_ESCAPE_R4

/-! The exact positive MP collar map into the old Cartesian open
spacetime is smooth on its genuine open source, including the
two actual sphere poles. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_signed_clock_primitive_smooth_on_positive_radius
    (m h:ℝ) : ContDiffOn ℝ ∞ (mpActualSignedShiftPrimitive m h) (Ioi (0:ℝ)) := by
  have V : ContDiffOn ℝ ∞ (fun r:ℝ=>(m/r+h)^2) (Ioi 0) :=
    ((contDiffOn_const.div contDiffOn_id (fun r (R:r∈Ioi (0:ℝ))=>(show 0<r from R).ne')).add contDiffOn_const).pow 2
  exact kn_actual_radial_smooth_primitive_from_its_exact_derivative (Ioi 0) isOpen_Ioi _
    (fun r=>(m/r+h)^2) V (fun r R=>norm_MP_actual_shift_primitive_derivative m h r R)

theorem mp_actual_native_signed_to_original_exterior_smoothOn
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let U:=knSignedOpenRadial (-δ) δ
    let X:=MPActualSignedCollar δ
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ContMDiffOn STModel STModel ∞ e e.source := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
  change ContMDiffOn STModel STModel ∞ e e.source
  intro c C
  have cn: e.source∈𝓝 c:=e.open_source.mem_nhds C
  have r0:0<c.2.1.val:=C
  let r:=fun z:X=>z.2.1.val
  let w:=fun z:X=>z.1
  let η:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)
  let Q:=fun j:Ix3=>fun z:X=>P.center i j+r z*z.2.2.val j
  let T:=fun z:X=>w z-ε*η (r z)
  let ψ:=fun z:X=>actualMPAssembleCartesian (T z,fun j=>Q j z)
  have G (a:Fin 5):ContMDiff STModel RModel ∞ (knGenuineProductObservations U a) :=
    kn_actual_open_product_observations_smooth_in_same_atlas U a
  have Hr : ContMDiff STModel RModel ∞ r:=G 1
  have Hw : ContMDiff STModel RModel ∞ w:=G 0
  have ηc : ContDiffAt ℝ ∞ η (r c):=
    ((mp_actual_original_signed_clock_primitive_smooth_on_positive_radius (P.mass i) (P.actualMPRegularBase i))
      (r c) r0).contDiffAt (Ioi_mem_nhds r0)
  have M : ContMDiffAt STModel RModel ∞ (η∘r) c := ηc.contMDiffAt.comp c Hr.contMDiffAt
  have Tc : ContMDiffAt STModel RModel ∞ T c := Hw.contMDiffAt.sub (contMDiffAt_const.mul M)
  have Qc (j:Ix3):ContMDiffAt STModel RModel ∞ (Q j) c :=
    contMDiffAt_const.add (Hr.contMDiffAt.mul (G j.succ.succ).contMDiffAt)
  have phi : ContMDiffAt STModel STModel ∞ ψ c := by
    have ψeq : ψ=(fun z:X=>T z • eAxis 0+
        (Q 0 z • eAxis (Fin.succ (0:Ix3))+(Q 1 z • eAxis (Fin.succ (1:Ix3))+Q 2 z • eAxis (Fin.succ (2:Ix3))))) := by
      funext z
      change T z • eAxis 0+(∑ j:Ix3,Q j z • eAxis j.succ)=_
      rw [Fin.sum_univ_three,add_assoc (Q 0 z • eAxis (Fin.succ (0:Ix3)))]
    rw [ψeq]
    exact (Tc.smul contMDiffAt_const).add
      (((Qc 0).smul contMDiffAt_const).add
        (((Qc 1).smul contMDiffAt_const).add ((Qc 2).smul contMDiffAt_const)))
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_target.mpr
  refine ⟨e.continuousOn.continuousAt cn,?_⟩
  apply phi.congr_of_eventuallyEq
  filter_upwards [cn] with z Z
  have H := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i ε δ d n sep z Z
  exact (actual_euclidean_open_subtype_forward_reads_the_original_value P.actualMPExteriorOpen (e c) (e z)).trans H

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_signed_clock_primitive_smooth_on_positive_radius
#print axioms EMClassification.MPCenters.mp_actual_native_signed_to_original_exterior_smoothOn
