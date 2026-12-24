import integration_tod3.RecoveryActualOriginalADMChartProducesPublishedStationaryNormalization
import TOD2_FORWARD_KN_ACTUAL_POSITIVE_RESCALE_OF_THE_ORIGINAL_KILLING_CLOCK_PRESERVES_THE_ENTIRE_CLASSIFICATION_INPUT_ITS_EXACT_DOMAIN_AND_EVERY_ORIGINAL_END_WITHOUT_CHANGING_THE_METRIC_OR_FIELD_M84

/-! The physical unit normalization is taken once, before the Ernst
deformation. Any genuine ADM receipt on that already retimed input
has scale one, regardless of the choice of its harmonic spatial chart.
This does not impose unit speed on the original bare generator. -/
namespace EMClassification.Tod3.Recovery
open Set Filter RestHarmonic Tod4 StationaryRicci ChartCovariance RestNewton SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_same_original_ADM_clock_is_already_unit_for_every_true_receipt_of_its_exact_retimed_physical_input
    (H : ClassificationInput (M := M) (S := S)) (τ : ℝ)
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) :
    let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    NormalizesAtEnd H' 1 ∧ ∀ τ' (D' : RestActualOriginalPhysicalEndReceipt H' τ'), D'.a=1 := by
  intro H'
  have norm := actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres H τ D p p1 lip
  have unit : NormalizesAtEnd H' 1 := by
    refine ⟨zero_lt_one,?_⟩
    intro ε ep
    obtain ⟨B,HB,price⟩ := norm.2 ε ep
    refine ⟨B,HB,?_⟩
    intro x hx
    let y := H.selectedEnd.ι x
    change |H.g y ((1:ℝ) • (D.a⁻¹ • H.T y)) ((1:ℝ) • (D.a⁻¹ • H.T y)) + 1| < ε
    simpa only [one_smul] using price x hx
  refine ⟨unit,?_⟩
  intro τ' D'
  have eq := actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock H' τ' D' 1 unit
  exact inv_eq_one.mp eq.symm

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.the_same_original_ADM_clock_is_already_unit_for_every_true_receipt_of_its_exact_retimed_physical_input
