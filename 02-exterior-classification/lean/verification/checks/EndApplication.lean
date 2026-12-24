import EndDirections
import Endpoint
import Joint

/- Adapter for both public statements at the original cut. In particular an
   extra input describing compactness is not needed if every end of the
   original closed cut is represented at infinity in the supplied AF charts. -/
namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace MeasureTheory
open C30RAudit C30RSeatEnds WedgeEdge ClassificationInput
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

/-- The `false` case is the original estimate E2. The `true` case keeps
the additional simultaneous data of Joint. These two outer existences are separate. -/
def estimatesFor (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (joint : Bool) : Prop :=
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
    (if joint then AuditJointEndData H' τ else
      C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce H' τ)

theorem from_all_cut_ends (H : ClassificationInput (M:=M) (S:=S))
    (directions : allDirectionsListed H) :
    ExteriorClassificationConclusion H ∧ readout H ∧
    (∃! k : ℕ, 0 < k ∧ Counts H k) ∧
    (∀ τ j, estimatesFor H τ j) := by
  have hc := (closed_iff_all_directions H).mpr directions
  have h := actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{u,v}.1 M S H hc
  refine ⟨h,from_statement H h,unique_positive_count H ((exact_compactness H).mp hc),?_⟩
  let : T2Space M := H.hausdorff
  let : SecondCountableTopology M := H.secondCountable
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro τ j
  cases j
  · exact c30rTod6_the_original_closed_AF_exterior_itself_pays_all_the_inner_and_outer_estimates_of_its_one_uncut_horizontal_section_on_the_same_actual_marked_roster H hc τ
  · exact (audit_joint_from_original H hc τ).2

def representedCut (A : AmbientRealization) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  allDirectionsListed A.data

theorem represented_on_recovery (A : AmbientRealization) {k : ℕ}
    (h : recovers A k) : representedCut A := by
  let := A.ambientTopology
  let := A.cutTopology
  let := A.ambientCharts
  let := A.cutCharts
  let := A.ambientManifold
  let := A.cutManifold
  exact (inner_iff_all_directions A.data).mp h.1

theorem both_realizations_have_represented_ends :
    (∀ p : KNParameters, ∃ A : AmbientRealization,
      A.readsKN p ∧ recovers A 1 ∧ representedCut A) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ P : MPCenters k, ∃ A : AmbientRealization,
      A.readsMP P ∧ recovers A k ∧ representedCut A) := by
  constructor
  · intro p
    obtain ⟨A,h,r⟩ := realized_KN p
    exact ⟨A,h,r,represented_on_recovery A r⟩
  · intro k hk P
    obtain ⟨A,h,r⟩ := realized_MP hk P
    exact ⟨A,h,r,represented_on_recovery A r⟩

#print axioms from_all_cut_ends
#print axioms both_realizations_have_represented_ends
#check from_all_cut_ends
end
end EMClassification.Tod4
