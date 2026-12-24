import integration_tod3.RestActualOriginalSectionHarmonicClock
import integration_tod3.RestActualOriginalClosedOrbitTails

/-! Cofinality of the same solved harmonic spatial coordinates.
It is enough that the forward map sends a compact old ball to a
bounded set. No independently chosen inverse or stronger exterior
decay of the time correction is needed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def restMassActualHarmonicSpatialForwardFromRaw
    (v : SpaceModel) (u : Ix4→SpaceModel→ℝ) (x : SpaceModel) : SpaceModel :=
  let X := normOriginalRestSpatialFrame v x
  X+normOriginalRestHarmonicSpatialDisplacement u X

theorem rest_mass_actual_true_harmonic_forward_spatial_from_raw
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ) (z : SpaceTimeModel) :
    normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u
      (normOriginalRestActualFourFrame a a0 v z))=
      restMassActualHarmonicSpatialForwardFromRaw v u (normOriginalRestDensitySpatialCL z) := by
  rw [norm_actual_rest_whole_harmonic_same_spatial_shear,
    rest_mass_actual_forward_rest_frame_same_spatial_projection]
  rfl

theorem rest_mass_actual_same_harmonic_inverse_raw_label_cofinal
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (uC : ∀ i,Continuous (u i))
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (inv : ∀ z,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z)
    (R τ : ℝ) :
    ∃ T : ℝ,∀ x : SpaceModel,T<‖x‖→
      R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
        (A.inverseChart (restTimeWrittenSlice τ x)))).2‖ := by
  let G := restMassActualHarmonicSpatialForwardFromRaw v u
  have dC : Continuous (normOriginalRestHarmonicSpatialDisplacement u) := by
    unfold normOriginalRestHarmonicSpatialDisplacement
    exact continuous_finsetSum _ (fun i _=>(uC i.succ).smul continuous_const)
  have GC : Continuous G :=
    (normOriginalRestSpatialFrame v).continuous.add (dC.comp (normOriginalRestSpatialFrame v).continuous)
  obtain ⟨T,TU⟩ := ((isCompact_closedBall (0:SpaceModel) R).image GC).isBounded.exists_norm_le
  refine ⟨T,fun x hx=>?_⟩
  let w := restTimeWrittenSlice τ x
  let z := (normOriginalRestActualFourFrame a a0 v).symm (A.inverseChart w)
  have ez : G (normOriginalRestDensitySpatialCL z)=x := by
    change restMassActualHarmonicSpatialForwardFromRaw v u (normOriginalRestDensitySpatialCL z)=x
    rw [←rest_mass_actual_true_harmonic_forward_spatial_from_raw a a0 v u z]
    change normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u
      ((normOriginalRestActualFourFrame a a0 v) ((normOriginalRestActualFourFrame a a0 v).symm
        (A.inverseChart w))))=x
    rw [ContinuousLinearEquiv.apply_symm_apply,inv]
    exact rest_mass_actual_harmonic_slice_density_projection τ x
  change R<‖(normOriginalTailFrame.symm z).2‖
  rw [norm_original_tail_frame_symm_space_reads_native_projection]
  by_contra! bad
  have inside : normOriginalRestDensitySpatialCL z∈Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using bad
  have X : x∈G '' Metric.closedBall 0 R := ⟨_,inside,ez⟩
  exact (not_lt_of_ge (TU _ X)) hx

#print axioms rest_mass_actual_true_harmonic_forward_spatial_from_raw
#print axioms rest_mass_actual_same_harmonic_inverse_raw_label_cofinal
end
end EMClassification.Tod3.RestHarmonic
