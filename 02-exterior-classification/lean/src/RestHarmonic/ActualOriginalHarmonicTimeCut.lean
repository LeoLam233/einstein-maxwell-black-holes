import integration_tod3.RestActualOriginalHarmonicOrbitLabel
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_HARMONIC_NATIVE_ORIENTATION_R3

/-! The exact original flow shift to any fixed harmonic time. The
spatial point is the original orbit's harmonic label, and the
endpoint is the same inverse of the same solved four coordinates. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem rest_mass_actual_written_time_and_space_reconstitute_same_point (z : SpaceTimeModel) :
    restTimeWrittenSlice (z 0) (normOriginalRestDensitySpatialCL z)=z := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (rest_time_written_slice_reads (z 0) (normOriginalRestDensitySpatialCL z) 0).1
  · rw [(rest_time_written_slice_reads (z 0) (normOriginalRestDensitySpatialCL z) j).2,
      ←norm_original_tail_frame_symm_space_reads_native_projection]
    rfl

theorem rest_mass_actual_forward_rest_frame_time_scale (a : ℝ) (a0 : 0<a) (v : SpaceModel) :
    normOriginalRestActualFourFrame a a0 v (eAxis 0)=a • eAxis 0 := by
  let J := normOriginalRestActualFourFrame a a0 v
  apply J.symm.injective
  rw [J.symm_apply_apply,map_smul,norm_original_rest_four_coefficients_are_true_time_scale,
    smul_smul,mul_inv_cancel₀ a0.ne',one_smul]

theorem rest_mass_actual_same_solved_harmonic_time_reads_original_flow
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ) (z : SpaceTimeModel) (t : ℝ) :
    let W := normActualRestWholeHarmonicCoordinates u ∘ normOriginalRestActualFourFrame a a0 v
    W (z+t • eAxis 0)=W z+(a*t) • eAxis 0 := by
  intro W
  let J := normOriginalRestActualFourFrame a a0 v
  have E : J (z+t • eAxis 0)=J z+(a*t) • eAxis 0 := by
    rw [map_add,map_smul,rest_mass_actual_forward_rest_frame_time_scale,smul_smul,mul_comm t a]
  change normActualRestWholeHarmonicCoordinates u (J (z+t • eAxis 0))=_
  rw [E,norm_actual_rest_whole_harmonic_coordinates_commute_time]
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_raw_time_translation_is_true_stationary_flow
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceTimeModel) (t : ℝ) :
    H.normTailPhysicalPoint (z+t • eAxis 0)=H.flow.eval t (H.normTailPhysicalPoint z) := by
  let J := normOriginalTailFrame.symm
  have E : J (z+t • eAxis 0)=J z+t • (1,(0:SpaceModel)) := by
    rw [map_add,map_smul,norm_original_tail_frame_symm_time_axis]
  change H.tailSweep (J (z+t • eAxis 0))=H.flow.eval t (H.tailSweep (J z))
  rw [E]
  change H.flow.eval ((J z).1+t*1) (H.selectedEnd.ι ((J z).2+t • (0:SpaceModel)))=
    H.flow.eval t (H.flow.eval (J z).1 (H.selectedEnd.ι (J z).2))
  rw [←H.flow.add,mul_one,smul_zero,add_zero,add_comm (J z).1 t]

theorem rest_mass_actual_flow_shift_reaches_same_fixed_harmonic_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (inv : ∀ z,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z)
    (z : SpaceTimeModel) (τ : ℝ) :
    let W := normActualRestWholeHarmonicCoordinates u ∘ normOriginalRestActualFourFrame a a0 v
    let w := W z
    restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart
      (restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL w))=
        H.flow.eval (a⁻¹*(τ-w 0)) (H.normTailPhysicalPoint z) := by
  intro W w
  let t := a⁻¹*(τ-w 0)
  let J := normOriginalRestActualFourFrame a a0 v
  have T : a*t=τ-w 0 := by
    unfold t
    rw [←mul_assoc,mul_inv_cancel₀ a0.ne',one_mul]
  have wshift : W (z+t • eAxis 0)=w+(τ-w 0) • eAxis 0 := by
    calc
      _=w+(a*t) • eAxis 0 := rest_mass_actual_same_solved_harmonic_time_reads_original_flow a a0 v u z t
      _=_ := by rw [T]
  have time0 : (w+(τ-w 0) • eAxis 0) 0=τ := by
    change w 0+(τ-w 0)*(eAxis 0) 0=τ
    rw [show (eAxis 0) 0=1 by rfl,mul_one]
    ring
  have space : normOriginalRestDensitySpatialCL (w+(τ-w 0) • eAxis 0)=
      normOriginalRestDensitySpatialCL w := by
    rw [map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,add_zero]
  have E : restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL w)=W (z+t • eAxis 0) := by
    rw [wshift]
    have R := rest_mass_actual_written_time_and_space_reconstitute_same_point (w+(τ-w 0) • eAxis 0)
    rwa [time0,space] at R
  rw [E]
  change H.normTailPhysicalPoint (J.symm (A.inverseChart
    (normActualRestWholeHarmonicCoordinates u (J (z+t • eAxis 0)))))=_
  rw [inv,J.symm_apply_apply]
  exact rest_mass_actual_raw_time_translation_is_true_stationary_flow H z t

#print axioms rest_mass_actual_written_time_and_space_reconstitute_same_point
#print axioms rest_mass_actual_forward_rest_frame_time_scale
#print axioms rest_mass_actual_same_solved_harmonic_time_reads_original_flow
#print axioms rest_mass_actual_raw_time_translation_is_true_stationary_flow
#print axioms rest_mass_actual_flow_shift_reaches_same_fixed_harmonic_cut
end
end EMClassification.Tod3.RestHarmonic
