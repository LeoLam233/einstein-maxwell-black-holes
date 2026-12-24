import integration_tod3.RestActualOriginalHarmonicKomarLens
import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_CORRECTION_INVERSE_DOMAIN_R3

/-! Original orbit labels of the same solved harmonic coordinates.
The spatial homeomorphism uses the actual correction's inverse;
there is no choice of a second asymptotic chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem rest_mass_actual_harmonic_slice_density_projection (τ : ℝ) (x : SpaceModel) :
    normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)=x := by
  calc
    _=∑ i : Ix3,(restTimeWrittenSlice τ x) i.succ • endUnitAxis i := by
      unfold normOriginalRestDensitySpatialCL
      rw [_root_.sum_apply]
      rfl
    _=∑ i : Ix3,x i • endUnitAxis i := Finset.sum_congr rfl
      (fun i _=>congrArg (fun a : ℝ=>a • endUnitAxis i) (rest_time_written_slice_reads τ x i).2)
    _=x := by
      simpa only [normOriginalRestDensityTimeZero,map_sum,map_smul,
        norm_original_actual_rest_density_spatialCL_succ] using norm_actual_original_density_timeZero_reads_same_X x

def restMassActualHarmonicSpatialUndo (u : Ix4→SpaceModel→ℝ) (p : ℝ≥0) (hp : p<1)
    (hpLip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u)) :
    SpaceModel ≃ₜ SpaceModel where
  toFun := normActualRestSpatialInverse (normOriginalRestHarmonicSpatialDisplacement u) p hp hpLip
  invFun := fun y=>y+normOriginalRestHarmonicSpatialDisplacement u y
  left_inv := (norm_actual_rest_spatial_inverse_two_exact_identities _ p hp hpLip).1
  right_inv := (norm_actual_rest_spatial_inverse_two_exact_identities _ p hp hpLip).2
  continuous_toFun := norm_actual_rest_spatial_inverse_all_points_continuous _ p hp hpLip
  continuous_invFun := continuous_id.add hpLip.continuous

def restMassActualHarmonicToRawOrbitLabel (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (p : ℝ≥0) (hp : p<1) (hpLip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u)) :
    SpaceModel ≃ₜ SpaceModel :=
  (restMassActualHarmonicSpatialUndo u p hp hpLip).trans (normOriginalRestSpatialFrame v).symm.toHomeomorph

theorem rest_mass_actual_inverse_reads_same_original_orbit_label
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (p : ℝ≥0) (hp : p<1) (hpLip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (C : A.coordinates=normActualRestWholeHarmonicCoordinates u)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) :
    (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart (restTimeWrittenSlice τ x)))).2=restMassActualHarmonicToRawOrbitLabel v u p hp hpLip x := by
  let z := A.inverseChart (restTimeWrittenSlice τ x)
  let P₀ := normOriginalRestDensitySpatialCL
  let D := normOriginalRestHarmonicSpatialDisplacement u
  have E₀ : normActualRestWholeHarmonicCoordinates u z=restTimeWrittenSlice τ x := by
    rw [←C]
    exact A.rightInverse _ hx
  have E : P₀ z+D (P₀ z)=x := by
    rw [←norm_actual_rest_whole_harmonic_same_spatial_shear u z,E₀,
      rest_mass_actual_harmonic_slice_density_projection]
  have I : normActualRestSpatialInverse D p hp hpLip x=P₀ z := by
    rw [←E]
    exact (norm_actual_rest_spatial_inverse_two_exact_identities D p hp hpLip).2 (P₀ z)
  change (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm z)).2=
    (normOriginalRestSpatialFrame v).symm (normActualRestSpatialInverse D p hp hpLip x)
  rw [norm_original_tail_frame_symm_space_reads_native_projection,
    norm_original_rest_four_inverse_spatial_projection,I]

theorem rest_mass_actual_original_raw_radius_cofinal_in_same_harmonic_orbit
    (v : SpaceModel) (u : Ix4→SpaceModel→ℝ) (u0 : ∀ i,u i 0=0)
    (p : ℝ≥0) (hp : p<1) (hpLip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (R : ℝ) (x : SpaceModel)
    (hx : (1+(p:ℝ))*‖(normOriginalRestSpatialFrame v).toContinuousLinearMap‖*R<‖x‖) :
    R<‖restMassActualHarmonicToRawOrbitLabel v u p hp hpLip x‖ := by
  let D := normOriginalRestHarmonicSpatialDisplacement u
  let J := normOriginalRestSpatialFrame v
  let k := normActualRestSpatialInverse D p hp hpLip
  let y := restMassActualHarmonicToRawOrbitLabel v u p hp hpLip x
  have D0 : D 0=0 := by simp [D,normOriginalRestHarmonicSpatialDisplacement,u0]
  have gt : ‖J.toContinuousLinearMap‖*R<‖k x‖ := by
    exact norm_actual_original_rest_same_shear_exterior_covers_far D p hp hpLip D0 _ x
      (by simpa only [mul_assoc] using hx)
  have eq : k x=J y := (J.apply_symm_apply (k x)).symm
  rw [eq] at gt
  have up : ‖J y‖≤‖J.toContinuousLinearMap‖*‖y‖ := J.toContinuousLinearMap.le_opNorm y
  exact lt_of_not_ge (fun h=>(not_lt_of_ge
    (up.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))) gt)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_H_harmonic_to_orbit_label_is_open_embedding
    (H : ClassificationInput (M:=M) (S:=S)) (h : SpaceModel ≃ₜ SpaceModel) :
    Topology.IsOpenEmbedding
      (fun x : {z : SpaceModel|H.R<‖h z‖}=>H.actualTailQuotient ⟨h x.val,x.property⟩) := by
  let Z := {z : SpaceModel|H.R<‖h z‖}
  let e : Z ≃ₜ H.FarLabel := {
    toFun := fun x=>⟨h x.val,x.property⟩
    invFun := fun y=>⟨h.symm y.val,by
      change H.R<‖h (h.symm y.val)‖
      simpa only [h.apply_symm_apply] using y.property⟩
    left_inv := fun x=>Subtype.ext (h.symm_apply_apply x.val)
    right_inv := fun y=>Subtype.ext (h.apply_symm_apply y.val)
    continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk (fun x=>x.property)
    continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y=>by
      change H.R<‖h (h.symm y.val)‖
      simpa only [h.apply_symm_apply] using y.property) }
  exact H.actualTailQuotient_openEmbedding.comp e.isOpenEmbedding

theorem rest_mass_actual_one_stationary_tail_orbit_reads_original_label
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) (y : H.FarLabel)
    (inD : H.tailSweep (t,y.val)∈H.outside) :
    H.actualOrbitProjection ⟨H.tailSweep (t,y.val),inD⟩=H.actualTailQuotient y := by
  symm
  apply Quotient.sound
  refine ⟨t,?_⟩
  change H.flow.eval t (H.actualTailCut y).val.val=H.tailSweep (t,y.val)
  rw [H.actualTailCut_val]
  rfl

#print axioms rest_mass_actual_harmonic_slice_density_projection
#print axioms restMassActualHarmonicToRawOrbitLabel
#print axioms rest_mass_actual_inverse_reads_same_original_orbit_label
#print axioms rest_mass_actual_original_raw_radius_cofinal_in_same_harmonic_orbit
#print axioms rest_mass_actual_H_harmonic_to_orbit_label_is_open_embedding
#print axioms rest_mass_actual_one_stationary_tail_orbit_reads_original_label
end
end EMClassification.Tod3.RestHarmonic
