import TOD2_C30R_ACTUAL_THE_TWO_REAL_SLICES_PRODUCE_ONE_GENUINE_HODGE_ORIENTED_DIRAC_METRIC_ATLAS_WITH_ITS_TRUE_GLOBAL_MAXWELL_AND_CURVATURE_CURRENTS_H798824BFFA_M117
import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116

/-! Passing to the actual simply connected spin rooms only restricts
sources and targets. The original normalized stationary box, its
orientation determinant and physical rows are used again in the
classifier; no new local field or frame sign is needed. -/
namespace EMClassification.Tod3.Recovery
open Set Function Tod4 RestHarmonic PairedGeometry SpinClifford SpinEnd ChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_actual_restriction_to_spin_rooms_keeps_the_original_positive_Hodge_true_constitutive_source_and_full_physical_induced_Gram_for_classification
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (A B : ActualSpatialMetricAtlas Q)
    (metric : B.metric=A.metric)
    (written : ∀q,(B.chart q : Q→SpaceModel)=(A.chart q : Q→SpaceModel))
    (read : ∀q,((B.chart q).symm : SpaceModel→Q)=((A.chart q).symm : SpaceModel→Q)) :
    (KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ B ↔
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ A) ∧
    (∀θ q S K f X db b,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ B θ q S K f X db b ↔
      KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ A θ q S K f X db b) ∧
    ((∀q z,B.metric q z=knActualOriginalSectionIntrinsicMetric B (fun q=>(σ q).val)
        (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q z) ↔
      (∀q z,A.metric q z=knActualOriginalSectionIntrinsicMetric A (fun q=>(σ q).val)
        (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q z)) := by
  refine ⟨?_,?_,?_⟩
  · simp only [KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent,
      restMassActualProductChartRead,written,read]
  · intro θ q W K f X db b
    simp only [KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt,
      restMassActualProductChartRead,written,read,metric]
  · have same(q : Q)(z : SpaceModel) :
        knActualOriginalSectionIntrinsicMetric B (fun q=>(σ q).val)
          (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q z =
        knActualOriginalSectionIntrinsicMetric A (fun q=>(σ q).val)
          (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q z := by
      unfold knActualOriginalSectionIntrinsicMetric
      rw [read q]
    constructor
    · intro h q z
      rw [←same q z,←metric]
      exact h q z
    · intro h q z
      rw [same q z,metric]
      exact h q z

#print axioms the_actual_restriction_to_spin_rooms_keeps_the_original_positive_Hodge_true_constitutive_source_and_full_physical_induced_Gram_for_classification
end
end EMClassification.Tod3.Recovery

