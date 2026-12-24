import C30RSeatSpin.OriginalPhysicalTheActualUnitExteriorContinuesEveryPositiveSharpParameterOnItsSameOriginalCofinalDoublesR4
import C30RTod6TheOriginalPhysicalExteriorAndItsOwnPositiveFillingBandsProduceOneUncutPositiveMaximalHorizontalSectionWithAllItsInnerLapseTraces

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.StationaryPrimitive Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Starting from the manuscript exterior, only the positive ADM unit of its Killing vector changes.  The metric, Maxwell field, exterior, counted ends and original cut are retained. -/
theorem c30rTod6_the_original_stationary_electrovac_exterior_has_one_uncut_horizontal_maximal_section_with_its_original_fields_and_all_counted_inner_lapse_traces
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod6OneOriginalOldAndOneUncutFinalHorizontalSectionOnTheSameCountedExterior H' τ:=by
  obtain ⟨Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,solved⟩:=c30rTod2_the_bare_original_exterior_and_its_same_true_ADM_unit_clock_pay_the_full_positive_parameter_continuation H core z₀ τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,
    c30rTod6_the_same_unit_physical_clock_and_its_original_positive_band_solutions_produce_the_uncut_horizontal_maximal_section_and_all_its_counted_inner_lapse_traces H' (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ solved⟩

/-- In the original compact-part / closed-AF-tail formulation the far mark and cofinal core are supplied by the original geometry itself. -/
theorem c30rTod6_the_original_compact_cut_and_its_closed_asymptotically_flat_ends_produce_the_same_uncut_horizontal_maximal_section
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod6OneOriginalOldAndOneUncutFinalHorizontalSectionOnTheSameCountedExterior H' τ:=by
  let core: H.OriginalMarkedCofinalCore:=(H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core).mp closedAF
  obtain ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,solved⟩:=c30rTod2_the_original_closed_AF_decomposition_itself_supplies_every_physical_positive_band H closedAF τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,
    c30rTod6_the_same_unit_physical_clock_and_its_original_positive_band_solutions_produce_the_uncut_horizontal_maximal_section_and_all_its_counted_inner_lapse_traces H' (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ solved⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_stationary_electrovac_exterior_has_one_uncut_horizontal_maximal_section_with_its_original_fields_and_all_counted_inner_lapse_traces
#print axioms EMClassification.Tod4.c30rTod6_the_original_compact_cut_and_its_closed_asymptotically_flat_ends_produce_the_same_uncut_horizontal_maximal_section
