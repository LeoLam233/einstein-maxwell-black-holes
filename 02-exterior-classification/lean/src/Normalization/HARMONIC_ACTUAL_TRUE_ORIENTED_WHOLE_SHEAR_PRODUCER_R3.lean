import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_CORRECTION_INVERSE_DOMAIN_R3
import TOD2_NORM_HARMONIC_ACTUAL_SMALL_INVERSE_POSITIVE_JACOBIAN_R2
import TOD2_NORM_HARMONIC_ACTUAL_TIME_AXIS_FROM_SAME_SHEAR_GROUP_R3

/-! Exact handoff to the same-metric covariance/Einstein–Maxwell
rest chart. The fixed-point inverse, the solved four waves, all
coordinates, the orientation and the stationary time column are
those of one map on a full cofinal original orbit tube. -/
namespace EMClassification
open Set Filter Metric Function
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1900000 in
theorem norm_actual_original_same_four_smooth_waves_produce_oriented_physical_shear
    (u:Ix4→SpaceModel→ℝ) (R:ℝ)
    (U0:∀i,u i 0=0) (S:∀i:Ix4,ContDiffOn ℝ ∞ (u i) {x:SpaceModel|R<‖x‖})
    (P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R))
    (Wave:∀z∈normActualRestPhysicalFarCoordinates R,∀i:Ix4,
      normOriginalActualWrittenWave P.g (normOriginalRestCorrectedCoordinate i (u i)) z=0)
    (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q (normActualRestWholeHarmonicDisplacement u))
    (p:ℝ≥0) (p1:p<1) (M:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u)) :
    let J:=normActualRestSpatialInverse (normActualRestWholeHarmonicDisplacement u) q q1 L
    let V:=J ⁻¹' (normActualRestPhysicalFarCoordinates R)
    ∃ A:RestActualSolvedHarmonicShear P V,
      A.coordinates=normActualRestWholeHarmonicCoordinates u ∧ A.inverseChart=J ∧
      normActualRestPhysicalFarCoordinates ((1+(p:ℝ))*R)⊆V := by
  intro J V
  let U:=normActualRestWholeHarmonicDisplacement u
  let F:=normActualRestWholeHarmonicCoordinates u
  let Ω:=normActualRestPhysicalFarCoordinates R
  have FF : ContDiffOn ℝ ∞ F Ω := contDiffOn_id.add
    (norm_actual_rest_whole_displacement_smooth_on_original_far u R S)
  have UU : ContDiffOn ℝ ∞ U Ω := norm_actual_rest_whole_displacement_smooth_on_original_far u R S
  obtain ⟨OV,JV⟩ := norm_actual_rest_whole_inverse_smooth_same_mapped_domain u R S q q1 L
  have Inv (z:SpaceTimeModel) : F (J z)=z :=
    (norm_actual_rest_spatial_inverse_two_exact_identities U q q1 L).1 z
  have J0 (z:SpaceTimeModel) (Z:z∈V) : 0<(actualChartJacobian J z).det := by
    have X : J z∈Ω := Z
    have D1 := ((UU (J z) X).contDiffAt (P.isOpen.mem_nhds X)).differentiableAt (by simp)
    have D2 := ((JV z Z).contDiffAt (OV.mem_nhds Z)).differentiableAt (by simp)
    have B : ‖fderiv ℝ U (J z)‖<(1:ℝ) :=
      (norm_fderiv_le_of_lipschitz ℝ L).trans_lt (by exact_mod_cast q1)
    exact norm_actual_same_small_written_inverse_positive_jacobian U J z D1 D2 B Inv
  have T := norm_actual_original_inverse_time_shift_produces_literal_time_column J V OV JV
    (fun z _=>Filter.Eventually.of_forall (norm_actual_rest_whole_inverse_translates_same_time u q q1 L z))
  let A : RestActualSolvedHarmonicShear P V :=
    { isOpen := OV
      coordinates := F
      inverseChart := J
      coordinatesSmooth := FF
      inverseSmooth := JV
      inverse_maps := fun _ Z=>Z
      rightInverse := fun z _=>Inv z
      positive := J0
      time := T
      solved := by
        intro z Z i
        have E : (fun w=>F w i)=normOriginalRestCorrectedCoordinate i (u i) :=
          funext (fun w=>norm_actual_rest_whole_harmonic_coord_reads_exactly_four_waves u w i)
        rw [E]
        exact Wave z Z i }
  refine ⟨A,rfl,rfl,?_⟩
  intro x X
  exact norm_actual_rest_whole_inverse_covers_same_spatial_tail u U0 R q q1 L p p1 M x X

end
end EMClassification
#print axioms EMClassification.norm_actual_original_same_four_smooth_waves_produce_oriented_physical_shear

