import integration_tod3.RestActualOriginalHarmonicCofinality
import integration_tod3.RestActualOriginalDOCHarmonicCutProduct

/-! The rebased physical DOC section contains the entire same
cofinal harmonic cut. Old radii and the timelike field floor
are recovered from the same coordinates, not new assumptions. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_DOC_product_matches_all_cofinal_harmonic_points_of_slice
    (H : ClassificationInput (M:=M) (S:=S))
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (uC : ∀ i,Continuous (u i))
    (R c τ : ℝ) {V : Set SpaceTimeModel}
    {P : RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R)}
    (A : RestActualSolvedHarmonicShear P V)
    (coords : A.coordinates=normActualRestWholeHarmonicCoordinates u)
    (left : ∀ z,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z)
    (right : ∀ z,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z)
    (domain : ∀ y : SpaceModel,c<‖y‖→ restTimeWrittenSlice τ y∈V) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ B : ℝ, 0<B ∧
    ∃ b : (ℝ × OrbitSpace H.flow H.outside) ≃ H.actualOutsideOpen,
      ContMDiff (RModel.prod CutModel) STModel ∞ b ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ b.symm ∧
      (∀ t q,H.actualOrbitProjection (b (t,q))=q) ∧
      (∀ t q,(b (t,q)).val=H.flow.eval t (b (0,q)).val) ∧
      ∀ y : SpaceModel,B<‖y‖→
        let x := restTimeWrittenSlice τ y
        let k₀ := (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
          (A.inverseChart x))).2
        x∈V ∧ H.R<‖k₀‖ ∧ H.TailFloor k₀ ∧
        ∀ k : H.FarLabel,k.val=k₀→
          (b (0,H.actualTailQuotient k)).val=
            restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart x := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨G,G0,b,bC,bI,bP,bT,ends⟩ :=
    rest_mass_actual_original_DOC_product_produces_fixed_same_harmonic_cut H a a0 v u R τ A coords left
  obtain ⟨F,_,Floor⟩ := H.tailSpatial_floor
  let D := max G F
  obtain ⟨L,far⟩ := rest_mass_actual_same_harmonic_inverse_raw_label_cofinal a a0 v u uC A right D τ
  let B := max 1 (max c L)
  have Bpos : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,Bpos,b,bC,bI,bP,bT,?_⟩
  intro y hy x k₀
  let J := normOriginalRestActualFourFrame a a0 v
  let z := J.symm (A.inverseChart x)
  have newfar : c<‖y‖ := ((le_max_left c L).trans (le_max_right 1 _)).trans_lt hy
  have oldfar : D<‖k₀‖ := far y (((le_max_right c L).trans (le_max_right 1 _)).trans_lt hy)
  have xV : x∈V := domain y newfar
  have old : H.R<‖k₀‖ := (G0.trans_le (le_max_left G F)).trans oldfar
  have hF : H.TailFloor k₀ := Floor _ ((le_max_right G F).trans_lt oldfar)
  refine ⟨xV,old,hF,?_⟩
  intro k kEq
  have kF : G≤‖k.val‖ := by
    rw [kEq]
    exact (le_max_left G F).trans oldfar.le
  have xk : normOriginalRestDensitySpatialCL (normOriginalTailFrame (0,k.val))=
      normOriginalRestDensitySpatialCL z := by
    rw [←norm_original_tail_frame_symm_space_reads_native_projection,
      normOriginalTailFrame.symm_apply_apply,kEq]
    exact norm_original_tail_frame_symm_space_reads_native_projection z
  have exactY :
      normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u
        (J (normOriginalTailFrame (0,k.val))))=y := by
    rw [rest_mass_actual_true_harmonic_forward_spatial_from_raw a a0 v u _,xk,
      ←rest_mass_actual_true_harmonic_forward_spatial_from_raw a a0 v u z]
    change normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u (J (J.symm (A.inverseChart x))))=y
    rw [J.apply_symm_apply,right]
    exact rest_mass_actual_harmonic_slice_density_projection τ y
  have E := ends k kF
  rw [exactY] at E
  exact E

#print axioms rest_mass_actual_original_DOC_product_matches_all_cofinal_harmonic_points_of_slice
end
end EMClassification.Tod3.RestHarmonic
