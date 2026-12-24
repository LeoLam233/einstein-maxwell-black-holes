import C30RTod6TheOriginalExteriorMeetsAllItsFiniteFacesChargedCylindersAndItsHarmonicEndOnTheSameUncutHorizontalSection
import C30REndDirections

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace MeasureTheory
open OriginalCutEnds C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.RestNewton Tod3.StationaryTransform Tod3.StationaryRicci
open Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SwitchedFlux
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux Tod3.StationaryPrimitive
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- All the end estimates of the original section, with the end clause of (iii).
The separation, countability and Borel instances are obtained from H. -/
theorem c30r_end_estimates_from_hypothesis_iii (H : ClassificationInput (M:=M) (S:=S))
    (directions : allDirectionsListed H) (τ : ℝ) :
  letI : T2Space M := H.hausdorff
  letI : SecondCountableTopology M := H.secondCountable
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (_z₀ : H.FarLabel) (Q₀ : ActualNormalizedErnstPotentials H)
    (D : RestActualOriginalPhysicalEndReceipt H τ),
    D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
    let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x => D.a⁻¹ • H.T x) ∧
    H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧
    H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
    NormalizesAtEnd H' 1 ∧ (∀ τ' (D' : RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
    C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce H' τ := by
  let : T2Space M := H.hausdorff
  let : SecondCountableTopology M := H.secondCountable
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact c30rTod6_the_original_closed_AF_exterior_itself_pays_all_the_inner_and_outer_estimates_of_its_one_uncut_horizontal_section_on_the_same_actual_marked_roster H
    (closed_of_hypothesis_iii H directions) τ
end
end EMClassification.Tod4
