import integration_tod3.RestActualOriginalHarmonicTimeCut
import integration_tod3.RestActualOriginalRawOrbitSection

/-! Smooth written harmonic clock on the genuine original orbit tail.
The native old radial condition permits the very same forward
harmonic four functions from C30R's four scalar equations. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000

theorem rest_mass_actual_forward_rest_frame_same_spatial_projection
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (z : SpaceTimeModel) :
    normOriginalRestDensitySpatialCL (normOriginalRestActualFourFrame a a0 v z)=
      normOriginalRestSpatialFrame v (normOriginalRestDensitySpatialCL z) := by
  let J := normOriginalRestActualFourFrame a a0 v
  have E := norm_original_rest_four_inverse_spatial_projection a a0 v (J z)
  rw [J.symm_apply_apply] at E
  change normOriginalRestDensitySpatialCL (J z)=_
  rw [E,(normOriginalRestSpatialFrame v).apply_symm_apply]

theorem rest_mass_actual_original_raw_far_is_same_preharmonic_far
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (R : ℝ) (z : SpaceTimeModel)
    (far : ‖(normOriginalRestSpatialFrame v).symm.toContinuousLinearMap‖*R<
      ‖normOriginalRestDensitySpatialCL z‖) :
    normOriginalRestActualFourFrame a a0 v z∈normActualRestPhysicalFarCoordinates R := by
  let L := normOriginalRestSpatialFrame v
  let x := normOriginalRestDensitySpatialCL z
  change R<‖normOriginalRestDensitySpatialCL (normOriginalRestActualFourFrame a a0 v z)‖
  rw [rest_mass_actual_forward_rest_frame_same_spatial_projection]
  change R<‖L x‖
  have U : ‖x‖≤‖L.symm.toContinuousLinearMap‖*‖L x‖ := by
    have h := L.symm.toContinuousLinearMap.le_opNorm (L x)
    simpa only [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using h
  by_contra! D
  exact (not_lt_of_ge (U.trans (mul_le_mul_of_nonneg_left D (norm_nonneg _)))) far

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_section_harmonic_clock_cinfty
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (eRead : ∀ a,(e a).val.val=H.flow.eval a.1 (H.selectedEnd.ι a.2.val))
    (s : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (R τ : ℝ)
    {V : Set SpaceTimeModel}
    {P : RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R)}
    (A : RestActualSolvedHarmonicShear P V)
    (q : OrbitSpace H.flow H.outside)
    (hq : s q∈H.actualOpenTailTube)
    (hf : H.TailFloor (normOriginalTailFrame.symm (restMassActualRawNativeTailRead H e (s q))).2)
    (far : ‖(normOriginalRestSpatialFrame v).symm.toContinuousLinearMap‖*R<
      ‖normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e (s q))‖) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffAt CutModel STModel ∞ s q →
    ContMDiffAt CutModel RModel ∞
      (fun p=>a⁻¹*(τ-(A.coordinates (normOriginalRestActualFourFrame a a0 v
        (restMassActualRawNativeTailRead H e (s p)))) 0)) q := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro hs
  let J := normOriginalRestActualFourFrame a a0 v
  let Z := restMassActualRawNativeTailRead H e ∘ s
  let K := A.coordinates ∘ J ∘ Z
  have sm : ContMDiffAt CutModel 𝓘(ℝ,SpaceTimeModel) ∞ Z q :=
    rest_mass_actual_raw_tail_read_smooth_on_true_section H e eRead s q hq hf hs
  have Jc : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞ J (Z q) :=
    J.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
  have dom : J (Z q)∈normActualRestPhysicalFarCoordinates R :=
    rest_mass_actual_original_raw_far_is_same_preharmonic_far a a0 v R (Z q) far
  have kc : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞ A.coordinates (J (Z q)) :=
    ((A.coordinatesSmooth _ dom).contDiffAt (P.isOpen.mem_nhds dom)).contMDiffAt
  have W : ContMDiffAt CutModel 𝓘(ℝ,SpaceTimeModel) ∞ K q := kc.comp q (Jc.comp q sm)
  have e0 : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) RModel ∞ (axisRead (0:Ix4)) (K q) :=
    (axisRead (0:Ix4)).contDiff.contDiffAt.contMDiffAt
  have scalar : ContMDiffAt CutModel RModel ∞ (fun p=>K p 0) q := e0.comp q W
  exact contMDiffAt_const.mul (contMDiffAt_const.sub scalar)

#print axioms rest_mass_actual_forward_rest_frame_same_spatial_projection
#print axioms rest_mass_actual_original_raw_far_is_same_preharmonic_far
#print axioms rest_mass_actual_original_section_harmonic_clock_cinfty
end
end EMClassification.Tod3.RestHarmonic
