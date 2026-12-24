import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalHarmonicOrbitLabel

/-! The exact original inverse harmonic writer determines all four
corrections. In particular passing from the old stationary product
to the matched product does not ask for a new shear bound or its
normalization at the original Cartesian origin. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Tod4 RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold NNReal
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_same_actual_ADM_inverse_requires_the_same_four_harmonic_corrections_and_keeps_the_original_spatial_contraction
    (D N : RestActualOriginalPhysicalEndReceipt H τ)
    (inv : ∀z,N.A.inverseChart z=D.A.inverseChart z) :
    N.u=D.u ∧
      (∀k : ℝ≥0,LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement D.u) →
        LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement N.u)) ∧
      (normOriginalRestHarmonicSpatialDisplacement N.u 0=normOriginalRestHarmonicSpatialDisplacement D.u 0) := by
  have map (x : SpaceTimeModel) :
      normActualRestWholeHarmonicCoordinates N.u x=normActualRestWholeHarmonicCoordinates D.u x := by
    let y := normActualRestWholeHarmonicCoordinates D.u x
    have h : N.A.inverseChart y=x := (inv y).trans (D.left x)
    calc
      normActualRestWholeHarmonicCoordinates N.u x =
          normActualRestWholeHarmonicCoordinates N.u (N.A.inverseChart y) := congrArg _ h.symm
      _ = y := N.right y
  have waves : N.u=D.u := by
    funext i x
    let z := restTimeWrittenSlice τ x
    have h := congrArg (fun v : SpaceTimeModel=>v i) (map z)
    change normActualRestWholeHarmonicCoordinates N.u z i=normActualRestWholeHarmonicCoordinates D.u z i at h
    rw [norm_actual_rest_whole_harmonic_coord_reads_exactly_four_waves N.u z i,
      norm_actual_rest_whole_harmonic_coord_reads_exactly_four_waves D.u z i] at h
    change axisRead i z+N.u i (normOriginalRestDensitySpatialCL z)=
      axisRead i z+D.u i (normOriginalRestDensitySpatialCL z) at h
    have row : normOriginalRestDensitySpatialCL z=x := rest_mass_actual_harmonic_slice_density_projection τ x
    rw [row] at h
    exact add_left_cancel h
  exact ⟨waves,fun k h=>waves.symm ▸ h,by rw [waves]⟩

#print axioms the_same_actual_ADM_inverse_requires_the_same_four_harmonic_corrections_and_keeps_the_original_spatial_contraction
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
