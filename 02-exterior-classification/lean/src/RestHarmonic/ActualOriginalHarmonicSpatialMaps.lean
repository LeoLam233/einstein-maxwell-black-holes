import integration_tod3.RestActualOriginalHarmonicCofinality
import integration_tod3.RestActualOriginalHarmonicTimeCut

/-! Spatial inverse in the true stationary quotient, read from the
same four-coordinate solution. Both inverse equations are proven by
the actual time-translation law, not an independent spatial solve. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def restMassActualRawSpatialInverseFromHarmonic
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (k : SpaceTimeModel→SpaceTimeModel)
    (τ : ℝ) (y : SpaceModel) : SpaceModel :=
  normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 v).symm (k (restTimeWrittenSlice τ y)))

theorem rest_mass_actual_same_spatial_inverse_reads_original_label
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (k : SpaceTimeModel→SpaceTimeModel)
    (τ : ℝ) (y : SpaceModel) :
    restMassActualRawSpatialInverseFromHarmonic a a0 v k τ y=
      (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm (k (restTimeWrittenSlice τ y)))).2 :=
  (norm_original_tail_frame_symm_space_reads_native_projection _).symm

theorem rest_mass_actual_original_and_harmonic_spatial_maps_both_exact
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ) (k : SpaceTimeModel→SpaceTimeModel)
    (left : ∀ z,k (normActualRestWholeHarmonicCoordinates u z)=z)
    (right : ∀ z,normActualRestWholeHarmonicCoordinates u (k z)=z) (τ : ℝ) :
    let G := restMassActualHarmonicSpatialForwardFromRaw v u
    let g := restMassActualRawSpatialInverseFromHarmonic a a0 v k τ
    Function.LeftInverse g G ∧ Function.RightInverse g G := by
  intro G g
  let J := normOriginalRestActualFourFrame a a0 v
  let W := normActualRestWholeHarmonicCoordinates u ∘ J
  constructor
  · intro y
    let z := normOriginalTailFrame (0,y)
    have Py : normOriginalRestDensitySpatialCL z=y := by
      rw [←norm_original_tail_frame_symm_space_reads_native_projection]
      exact congrArg Prod.snd (normOriginalTailFrame.symm_apply_apply (0,y))
    have Ey : normOriginalRestDensitySpatialCL (W z)=G y :=
      (rest_mass_actual_true_harmonic_forward_spatial_from_raw a a0 v u z).trans (congrArg G Py)
    let t := a⁻¹*(τ-(W z) 0)
    have atime : a*t=τ-(W z) 0 := by
      unfold t
      rw [←mul_assoc,mul_inv_cancel₀ a0.ne',one_mul]
    have Wt : W (z+t • eAxis 0)=W z+(τ-(W z) 0) • eAxis 0 := by
      calc
        _=W z+(a*t) • eAxis 0 :=
          rest_mass_actual_same_solved_harmonic_time_reads_original_flow a a0 v u z t
        _=_ := by rw [atime]
    have W0 : (W (z+t • eAxis 0)) 0=τ := by
      rw [Wt]
      change (W z) 0+(τ-(W z) 0)*((eAxis 0) 0)=τ
      rw [show (eAxis 0) 0=1 by rfl,mul_one]
      ring
    have Wsp : normOriginalRestDensitySpatialCL (W (z+t • eAxis 0))=G y := by
      rw [Wt,map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,add_zero,Ey]
    have R : restTimeWrittenSlice τ (G y)=W (z+t • eAxis 0) := by
      rw [←W0,←Wsp]
      exact rest_mass_actual_written_time_and_space_reconstitute_same_point _
    change normOriginalRestDensitySpatialCL (J.symm (k (restTimeWrittenSlice τ (G y))))=y
    rw [R]
    change normOriginalRestDensitySpatialCL (J.symm
      (k (normActualRestWholeHarmonicCoordinates u (J (z+t • eAxis 0)))))=y
    rw [left,J.symm_apply_apply,map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,
      smul_zero,add_zero,Py]
  · intro y
    let x := restTimeWrittenSlice τ y
    let z := J.symm (k x)
    change restMassActualHarmonicSpatialForwardFromRaw v u (normOriginalRestDensitySpatialCL z)=y
    rw [←rest_mass_actual_true_harmonic_forward_spatial_from_raw a a0 v u z]
    change normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u (J (J.symm (k x))))=y
    rw [J.apply_symm_apply,right]
    exact rest_mass_actual_harmonic_slice_density_projection τ y

theorem rest_mass_actual_same_spatial_inverse_smooth_on_cofinal_written_end
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (τ R : ℝ)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (dom : ∀ y : SpaceModel,R<‖y‖→ restTimeWrittenSlice τ y∈V) :
    ContDiffOn ℝ ∞ (restMassActualRawSpatialInverseFromHarmonic a a0 v A.inverseChart τ)
      {y : SpaceModel|R<‖y‖} := by
  let J := (normOriginalRestActualFourFrame a a0 v).symm
  have slC : ContDiff ℝ ∞ (restTimeWrittenSlice τ) := contDiff_const.add restSpatialToSpaceTime.contDiff
  have Z := A.inverseSmooth.comp slC.contDiffOn dom
  have Jc : ContDiff ℝ ∞ J := J.toContinuousLinearMap.contDiff
  exact normOriginalRestDensitySpatialCL.contDiff.comp_contDiffOn (Jc.comp_contDiffOn Z)

#print axioms rest_mass_actual_same_spatial_inverse_reads_original_label
#print axioms rest_mass_actual_original_and_harmonic_spatial_maps_both_exact
#print axioms rest_mass_actual_same_spatial_inverse_smooth_on_cofinal_written_end
end
end EMClassification.Tod3.RestHarmonic
