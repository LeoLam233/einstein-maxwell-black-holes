import integration_tod3.RecoveryActualStaticPhysicalHorizontalSlotsGiveFullForwardAndInverseTensors
import integration_tod3.RecoveryActualOriginalOrbitalLapseAndNativeSpaceHaveNoStationaryJetBeforeModels
import integration_tod3.RecoveryActualPredevelopmentInversePhaseIsTheOriginalPhysicalMaxwellTensor

/-! Actual zero-shift forward equations on the tangent space of the
physical static slice. The original normalized clock/true harmonic
lapse and all chart displacements have their time derivatives
calculated from the very original flow. No global model or old
four-tangent inverse equality occurs among these data. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryRealTwoLegs {V:Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (g:V→L[ℝ]V→L[ℝ]ℝ) : V→ₗ[ℝ]V→ₗ[ℝ]ℝ where
  toFun v:=(g v).toLinearMap
  map_add' v w:=by ext u;simp
  map_smul' c v:=by ext u;simp

def actualRecoveryOriginalForwardStaticSliceSlots
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) : Prop :=
  let W:=actualOrientedDual D.orientation H.g H.F
  let E:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
  let x:=z.val
  let q:=H.actualOrbitProjection z
  let N:=actualRecoveryOriginalOrbitLapse H u
  let t:=(mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x:TVec x→L[ℝ]ℝ).toLinearMap
  let dN:=(mfderiv STModel RModel N x:TVec x→L[ℝ]ℝ).toLinearMap
  let dX:=(mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x:TVec x→L[ℝ]SpaceModel).toLinearMap
  let T:=D.a⁻¹ • H.T x
  let K:=mpScale (N x)
  let J:=actualRecoveryStaticForwardMap T ((1-K) • t) K
  actualRecoveryForwardStaticSlots (N x) (A.metric q (A.chart q q)) T t dN dX
    (K • actualRecoveryTrueBilinearPull (actualRecoveryRealTwoLegs (H.g x)) J)
    (actualRecoveryTrueBilinearPull (actualRecoveryRealTwoLegs (E x)) J)

theorem actual_recovery_original_static_slice_slots_for_the_same_H_Maxwell_give_the_full_original_inverse
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (slots:∀z,actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let W:=actualOrientedDual D.orientation H.g H.F
    let E:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
    ContMDiff CutModel STModel ∞ σ →
    ∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u E z := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro W E ss z
  let x:=z.val
  let q:=H.actualOrbitProjection z
  let N:=actualRecoveryOriginalOrbitLapse H u
  let T:=D.a⁻¹ • H.T x
  let t:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
  let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x
  have nt:N x=Real.exp (u q):=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have pos:0<N x:=nt.symm ▸ Real.exp_pos _
  have tc:t T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss z
  obtain ⟨n0,x0⟩:=actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T H D σ A u z q D.a⁻¹
  exact actual_recovery_only_forward_physical_section_slots_invert_genuine_old_metric_and_electric_field
    (N x) pos (A.metric q (A.chart q q)) T t.toLinearMap dN.toLinearMap dX.toLinearMap tc n0 x0
    (actualRecoveryRealTwoLegs (H.g x)) (actualRecoveryRealTwoLegs (E x)) (slots z)

#print axioms actual_recovery_original_static_slice_slots_for_the_same_H_Maxwell_give_the_full_original_inverse
end
end EMClassification.Tod3.Recovery