import integration_tod3.RestActualOriginalHarmonicBChart
import integration_tod3.RestActualOriginalWholeStationaryHarmonic
import integration_tod3.RestActualOriginalHarmonicTailAmbientGerms

/-! An actual graph over the original DOC product has a written
height on the same solved harmonic end. Original flow time is
not the normalized harmonic time; their exact factor is (a). -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_same_original_harmonic_inverse_then_rest_inverse_time
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (z : SpaceTimeModel) (t : ℝ) :
    let J := (normOriginalRestActualFourFrame D.a D.a0 D.m).symm
    J (D.A.inverseChart (z+(D.a*t) • eAxis 0))=J (D.A.inverseChart z)+t • eAxis 0 := by
  intro J
  rw [D.time,map_add,map_smul,norm_original_rest_four_coefficients_are_true_time_scale,
    smul_smul]
  have E : D.a*t*D.a⁻¹=t := by
    rw [mul_right_comm,mul_inv_cancel₀ D.a0.ne',one_mul]
  rw [E]

theorem rest_mass_actual_same_harmonic_physical_point_translates_by_true_flow
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (z : SpaceTimeModel) (t : ℝ) :
    restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
      (z+(D.a*t) • eAxis 0)=H.flow.eval t
        (restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart z) := by
  change H.normTailPhysicalPoint ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
    (D.A.inverseChart (z+(D.a*t) • eAxis 0)))=
      H.flow.eval t (H.normTailPhysicalPoint ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
        (D.A.inverseChart z)))
  rw [rest_mass_actual_same_original_harmonic_inverse_then_rest_inverse_time H τ D z t,
    rest_mass_actual_raw_time_translation_is_true_stationary_flow]

theorem rest_mass_actual_harmonic_physical_time_shift_preserves_exact_raw_spatial_label
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (z : SpaceTimeModel) (t : ℝ) :
    let J := (normOriginalRestActualFourFrame D.a D.a0 D.m).symm
    (normOriginalTailFrame.symm (J (D.A.inverseChart (z+t • eAxis 0)))).2=
      (normOriginalTailFrame.symm (J (D.A.inverseChart z))).2 := by
  intro J
  let u := D.a⁻¹*t
  have T : D.a*u=t := by
    dsimp only [u]
    rw [←mul_assoc,mul_inv_cancel₀ D.a0.ne',one_mul]
  conv_lhs => rw [← T]
  rw [rest_mass_actual_same_original_harmonic_inverse_then_rest_inverse_time H τ D z u,
    map_add,map_smul,norm_original_tail_frame_symm_time_axis]
  change _+u • (0:SpaceModel)=_
  rw [smul_zero,add_zero]

def restMassActualOriginalGraphSection
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ) (q : OrbitSpace H.flow H.outside) : M :=
  (D.product (u q,q)).val

def restMassActualOriginalGraphHarmonicHeight
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (u : OrbitSpace H.flow H.outside→ℝ) (y : SpaceModel) : ℝ :=
  D.a*u (e.symm y)

theorem rest_mass_actual_original_product_graph_same_harmonic_height_exact
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (u : OrbitSpace H.flow H.outside→ℝ) (y : SpaceModel) (hy : y∈e.target) :
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    restMassActualOriginalGraphSection H τ D u (e.symm y)=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
        (restTimeWrittenSlice (τ+v y) y) := by
  intro v
  change (D.product (u (e.symm y),e.symm y)).val=
    restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
      (restTimeWrittenSlice (τ+D.a*u (e.symm y)) y)
  rw [D.flow,cut y hy,←rest_mass_actual_written_time_translate_axis_exact,
    rest_mass_actual_same_harmonic_physical_point_translates_by_true_flow H τ D]

set_option linter.style.haveILetI false in
theorem rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (u : OrbitSpace H.flow H.outside→ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn CutModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel RModel ∞ u →
      ContDiffOn ℝ ∞ (restMassActualOriginalGraphHarmonicHeight H τ D e u) e.target := by
  intro ek uk
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  have W : ContMDiffOn NativeSpaceModel RModel ∞ (u ∘ e.symm) e.target := by
    have U : ContMDiffOn CutModel RModel ∞ u (Set.univ : Set (OrbitSpace H.flow H.outside)) := uk.contMDiffOn
    exact U.comp ek (fun _ _=>Set.mem_univ _)
  have F : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target := contMDiffOn_iff_contDiffOn.mp W
  exact contDiffOn_const.mul F

#print axioms rest_mass_actual_same_original_harmonic_inverse_then_rest_inverse_time
#print axioms rest_mass_actual_same_harmonic_physical_point_translates_by_true_flow
#print axioms rest_mass_actual_harmonic_physical_time_shift_preserves_exact_raw_spatial_label
#print axioms rest_mass_actual_original_product_graph_same_harmonic_height_exact
#print axioms rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar
end
end EMClassification.Tod3.RestHarmonic
