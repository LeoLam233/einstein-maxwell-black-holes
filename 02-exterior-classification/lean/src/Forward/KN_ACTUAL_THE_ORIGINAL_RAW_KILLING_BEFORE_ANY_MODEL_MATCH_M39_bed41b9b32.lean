import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SOURCE_LOG_RADIUS_FORCES_P_R_MINUS_ONE_AND_THE_TRUE_POSITIVE_LAPSE_ON_EVERY_NORMALIZED_POLAR_POINT_M39
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ROTATED_SPHERE_AND_RADIAL_CONE_MAP_HAVE_THE_REQUIRED_DERIVATIVE_ON_EVERY_PHYSICAL_POLAR_CHORD_M37

/-! The orbit read on the actual physical back map does not have to be
registered point by point. It is the original quotient of the Killing
flow, even if the chosen global section moves in space and time. On
every off-axis open room this gives germs, not just scalar point values. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function KNConverse RestHarmonic Tod4 SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

def knActualRawPolarSectionPointInDOC (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (P:KNConverse.Parameters) (d:ℝ)
    (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (y:E):H.actualOutsideOpen:=
  let z:=knActualQToShiftedCartesian P (knActualUnitPolarToNativeQ D.sameADMMass y)
  let v:=knActualPhysicalCartesianToDevelopedLabels D.sameADMMass (actualRoundLapseScale d) d c A (restActualGraphProjection z)
  stationaryRestriction H.flow H.outside H.outside_stationary (z 0/D.a)
    (σ (knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v))

theorem kn_actual_the_physical_Killing_orbit_of_the_entire_normalized_polar_back_map_is_its_one_constructed_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d:ℝ) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q) (y:E):
    let z:=knActualQToShiftedCartesian P (knActualUnitPolarToNativeQ D.sameADMMass y)
    let v:=knActualPhysicalCartesianToDevelopedLabels D.sameADMMass (actualRoundLapseScale d) d c A (restActualGraphProjection z)
    let q:=knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v
    let x:=knActualRawPolarSectionPointInDOC H D P d c A o Q σ y
    x.val=knActualOriginalRawFlowAndRoundSection H τ D d c A o Q σ z ∧ H.actualOrbitProjection x=q := by
  intro z v q x
  have same:H.actualOrbitProjection (σ q)=H.actualOrbitProjection x:=Quotient.sound ⟨z 0/D.a,rfl⟩
  exact ⟨rfl,same.symm.trans (sect q)⟩

theorem kn_actual_the_true_original_flow_quotient_of_the_raw_inverse_polar_chart_gives_the_radial_lapse_and_developed_germs
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d:ℝ) (mp:0<D.sameADMMass) (d0:0≤d) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (p N:OrbitSpace H.flow H.outside→ℝ) (source:∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧
      dist (Q q).val c=actualRoundLapseRadius d (p q) (N q))
    (y:E) (rd:d<axisRead 1 y-1) (angle:axisRead 2 y∈Ioo 0 Real.pi):
    let q:=fun z:E=>H.actualOrbitProjection (knActualRawPolarSectionPointInDOC H D P d c A o Q σ z)
    ∀ᶠ z in 𝓝 y,p (q z)=axisRead 1 z-1 ∧ N (q z)=knActualUnitRoundLapse d (axisRead 1 z) ∧
      (Q (q z)).val=c+A.symm (knActualDimensionlessConePolarVector d (actualRecoveryTrueSpatialPart z)) := by
  intro q
  have rad:∀ᶠ z in 𝓝 y,d<axisRead 1 z-1:=((axisRead 1).continuous.sub continuous_const).continuousAt.eventually (Ioi_mem_nhds rd)
  have ang:∀ᶠ z in 𝓝 y,axisRead 2 z∈Ioo 0 Real.pi:=(axisRead 2).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds angle)
  filter_upwards [rad,ang] with z hz az
  have orb:=(kn_actual_the_physical_Killing_orbit_of_the_entire_normalized_polar_back_map_is_its_one_constructed_orbit H D P d c A o Q σ sect z).2
  have pair:=kn_actual_every_original_inverse_polar_orbit_gives_its_true_p_and_N_in_the_real_source_fields P D.sameADMMass d mp d0 pm o c A Q p N source z hz az
  have label:=(kn_actual_forward_normalized_polar_back_chart_returns_the_true_radial_developed_point_and_not_its_off_region_default P D.sameADMMass d mp d0 pm o c A Q z hz az).2.2
  dsimp only [q]
  rw [orb]
  exact ⟨pair.1,pair.2,label⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_original_flow_quotient_of_the_raw_inverse_polar_chart_gives_the_radial_lapse_and_developed_germs
