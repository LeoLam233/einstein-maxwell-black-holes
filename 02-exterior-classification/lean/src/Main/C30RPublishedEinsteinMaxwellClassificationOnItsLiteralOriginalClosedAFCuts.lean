import C30RSeatSpin.OriginalPhysicalTheSameBareClosedEndExteriorProducesItsActualMeasuredDiracEqualityInItsOriginalUnitClock
import C30RTod5WithTheActualMeasuredDiracEqualityTheOriginalClosedEndRosterClassifiesTheGenuineExteriorInItsOwnOriginalClockR3

/-! The published classification, on the original compact-with-closed-AF-ends
cut, with the original stationary time and both actual ambient realizations. -/

namespace EMClassification

open MeasureTheory

universe uM uS

/-- The paper's forward classification and both actual converse realizations.
The unit-clock Dirac construction is done on the same original exterior;
recognition returns to the given spacetime and its original stationary field. -/
theorem actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts :
    LiteralC30RPublishedClassificationWithOriginalCuts.{uM,uS} := by
  refine Tod4.c30rTod5_the_actual_native_measured_roster_on_each_original_closed_cut_completes_the_literal_published_classification_target 0 ?_
  intro M S topM chartM manM topS chartS manS H closedAF
  letI : T2Space M := H.hausdorff
  letI : SecondCountableTopology M := H.secondCountable
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  exact Tod4.c30rTod2_the_original_closed_AF_exterior_owns_its_native_measured_dirac_roster_in_its_actual_unit_clock H closedAF 0

end EMClassification

#print axioms EMClassification.actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts
