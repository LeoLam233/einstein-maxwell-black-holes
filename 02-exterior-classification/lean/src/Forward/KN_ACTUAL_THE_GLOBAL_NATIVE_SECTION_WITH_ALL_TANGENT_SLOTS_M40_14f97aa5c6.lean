import TOD2_FORWARD_KN_ACTUAL_THE_NORMALIZED_POLAR_BASE_AND_MASS_LATITUDE_TANGENT_MAP_ARE_ONE_GENUINE_SMOOTH_COORDINATE_CHANGE_M37
import TOD2_FORWARD_KN_ACTUAL_THE_INVERSE_FOUR_CHART_AND_EVERY_TANGENT_JET_ARE_ORIGINAL_FLOW_SECTION_AND_DEVELOPED_ORBIT_EXPRESSIONS_M31
import integration_tod3.RecoveryActualOriginalTimeNormalizationBeforeAnyStaticDevelopment

/-! The physical section clock itself, not an arbitrarily assigned
covector, pulls back to dt on the normalized polar chart. Its
unscaled value is M t even with an original non-horizontal section. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function RestHarmonic Tod4 KNConverse
open scoped Topology Manifold Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_raw_original_flow_section_clock_follows_the_true_dimensionful_Cartesian_time_before_any_model
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (d:ℝ) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q) (z:E):
    actualRecoveryOriginalSectionClock H D σ (knActualOriginalRawFlowAndRoundSection H τ D d c A o Q σ z)=axisRead 0 z := by
  let v:=knActualPhysicalCartesianToDevelopedLabels D.sameADMMass (actualRoundLapseScale d) d c A (restActualGraphProjection z)
  let q:=knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v
  let x:=σ q
  let t:=z 0/D.a
  let T:=actualRecoveryOriginalSectionClock H D σ
  have zero:T x.val=0:=by
    change actualRecoveryExtendDOC H 0 _ x.val=0
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ x]
    change D.a*((D.product.symm x).1-(D.product.symm (σ (H.actualOrbitProjection (σ q)))).1)=0
    rw [sect,sub_self,mul_zero]
  obtain ⟨w,addr,_,clock⟩:=actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit H D σ x t
  change T w.val=T x.val+D.a*t at clock
  change T (H.flow.eval t x.val)=axisRead 0 z
  rw [←addr,clock,zero,zero_add]
  change D.a*(z 0/D.a)=z 0
  field_simp [D.a0.ne']

theorem kn_actual_the_true_section_clock_on_the_unit_polar_chart_is_adapted_on_all_points_and_its_genuine_differential_is_dt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d:ℝ) (mp:0<D.sameADMMass)
    (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q):
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d c A o Q σ
    let back:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ D.sameADMMass
    let t:=fun x:M=>actualRecoveryOriginalSectionClock H D σ x/D.sameADMMass
    (t∘back)=(axisRead 0:E→L[ℝ]ℝ) ∧ ∀y:E,fderiv ℝ (t∘back) y=axisRead 0 := by
  intro raw back t
  have eq:(t∘back)=(axisRead 0:E→L[ℝ]ℝ):=by
    funext y
    let z:=knActualUnitPolarToNativeQ D.sameADMMass y
    let h:=knActualQToShiftedCartesian P
    have c0:=kn_actual_raw_original_flow_section_clock_follows_the_true_dimensionful_Cartesian_time_before_any_model H D d c A o Q σ sect (h z)
    have h0:axisRead 0 (h z)=axisRead 0 z:=by
      change (axisRead 0 z)*(eAxis 0 0)+0=axisRead 0 z
      simp [eAxis]
    have z0:axisRead 0 z=D.sameADMMass*axisRead 0 y:=by rw [show z=_ from kn_actual_dimensionless_polar_chart_read D.sameADMMass y];rfl
    change actualRecoveryOriginalSectionClock H D σ (raw (h z))/D.sameADMMass=axisRead 0 y
    rw [show actualRecoveryOriginalSectionClock H D σ (raw (h z))=axisRead 0 (h z) from c0,h0,z0]
    field_simp [mp.ne']
  exact ⟨eq,fun y=>eq.symm ▸ (axisRead 0).hasFDerivAt.fderiv⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_section_clock_on_the_unit_polar_chart_is_adapted_on_all_points_and_its_genuine_differential_is_dt
