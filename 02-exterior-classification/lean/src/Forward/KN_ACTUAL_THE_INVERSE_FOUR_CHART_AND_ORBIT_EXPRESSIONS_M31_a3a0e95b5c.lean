import TOD2_FORWARD_KN_ACTUAL_THE_ROUND_CYLINDER_ORBIT_AND_ORIGINAL_MASS_SELECT_THE_FULL_CARTESIAN_KN_TARGET_AND_ITS_REAL_CLOCK_M27

/-! Construct the inverse on the original section, with no hypothetical
field-identifying chart. The C supplied by global cylindrical recovery
must agree with this original stationary-flow expression at each point
of the open Cartesian exterior, and hence on all true tangent germs.
It now makes sense to state the forward transformed-slice field
readings before the model or its matched chart has been chosen. -/
namespace EMClassification.Tod3.Recovery
open Classical
open Set Filter Function Metric KNConverse KNParameters ConverseGlue RestHarmonic Tod4 SpinClifford
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

def knActualGlobalRoundOrbitInverse {B:Type*} [TopologicalSpace B] (o:B) (c:SpaceModel) (r:ℝ)
    (Q:B≃ₜactualRecoveryRadialExterior c r) (z:SpaceModel):B:=
  @dite B (z∈actualRecoveryRadialExterior c r) (Classical.propDecidable _) (fun h=>Q.symm ⟨z,h⟩) (fun _=>o)

def knActualOriginalRawFlowAndRoundSection
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (d:ℝ) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (o:OrbitSpace H.flow H.outside) (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (z:E):M:=
  let v:=knActualPhysicalCartesianToDevelopedLabels D.sameADMMass (actualRoundLapseScale d) d c A (restActualGraphProjection z)
  H.flow.eval (z 0/D.a) (σ (knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v)).val

theorem kn_actual_entire_inverse_cartesian_chart_and_derivative_equal_the_same_original_flow_section_reads
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (M0:0<D.sameADMMass) (a β d:ℝ) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1)
    (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):
    let p:=knActualRoundParameters D.sameADMMass a β d M0 a0 unit
    let U:=knActualShiftedFourCartesianOpen p.toPhysicalConverse
    let b:=knActualOriginalRawFlowAndRoundSection H τ D d c A o Q σ
    let f:=knActualDevelopedLabelsToPhysicalCartesian D.sameADMMass (actualRoundLapseScale d) d c A
    ∀C:ChartDiffeo H.outside (U:Set E),
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (f (Q q).val)) →
      ∀z∈U,C.invFun z=b z ∧ mfderiv STModel STModel C.invFun z=mfderiv STModel STModel b z := by
  classical
  intro p U b f C coord
  let m:=D.sameADMMass
  let k:=actualRoundLapseScale d
  let g:=knActualPhysicalCartesianToDevelopedLabels m k d c A
  have kp:0<k:=actual_round_lapse_scale_positive d
  have R:outer p.toPhysicalConverse-p.toPhysicalConverse.M=m*d:=by
    rw [p.actual_converse_has_published_root,(kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d M0 a0 d0 unit).1]
    change m+m*d-m=m*d
    ring
  have point (z:E) (hz:z∈U):C.invFun z=b z:=by
    let v:=restActualGraphProjection z
    have far:m*d<‖v‖:=by
      change outer p.toPhysicalConverse-p.toPhysicalConverse.M<‖knActualCartesianSpatialCL z‖ at hz
      rw [R,kn_actual_shifted_Cartesian_spatial_projection_is_published] at hz
      exact hz
    obtain ⟨gv,fg,_⟩:=(kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius m k d M0 kp d0 c A).2 v far
    let q:=knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q (g v)
    have inv:(Q q).val=g v:=by
      have valid:g v∈actualRecoveryRadialExterior c (actualRoundInnerRadius d):=gv
      simp [q,knActualGlobalRoundOrbitInverse,valid]
    have clock:D.a*(z 0/D.a)=z 0:=by field_simp [D.a0.ne']
    have proj:restTimeWrittenSlice (z 0) v=z:=by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact (rest_time_written_slice_reads (z 0) v 0).1
      · exact (rest_time_written_slice_reads (z 0) v j).2
    have back:C.toFun (b z)=z:=by
      change C.toFun (H.flow.eval (z 0/D.a) (σ q).val)=z
      have backspace:f (g v)=v:=fg
      rw [coord,clock,inv,backspace,proj]
    have in0:b z∈H.outside:=(stationaryRestriction H.flow H.outside H.outside_stationary (z 0/D.a) (σ q)).property
    exact (congrArg C.invFun back).symm.trans (C.left_inv in0)
  intro z hz
  have germ:C.invFun=ᶠ[𝓝 z]b:=(U.isOpen.eventually_mem hz).mono (fun x hx=>point x hx)
  exact ⟨point z hz,germ.mfderiv_eq⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_entire_inverse_cartesian_chart_and_derivative_equal_the_same_original_flow_section_reads
