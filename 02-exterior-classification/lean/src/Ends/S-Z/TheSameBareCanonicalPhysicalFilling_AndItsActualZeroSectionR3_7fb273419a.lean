import C30RSeatEndsEachRetainedOriginalTerminalModelOfTheSameFourPhysicalClocksCanBeEnrichedByItsActualCanonicalFullSharpFamilyInPlaceWithoutRechoosingTheExtremeAngle
import C30RSeatEndsEachGenuineRimWriterOfTheSameCanonicalGlobalSharpSpacetimeClockAlreadyOwnsTheModTwoCycleFillingOfItsUnchangedIntrinsicAngularLabelR5
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω₀" => (ℝ×ℝ)
theorem the_bare_original_exterior_produces_its_one_canonical_Ernst_gauge_actual_global_temporal_clock_physical_filling_and_the_whole_sharp_metric_family_on_every_one_of_its_own_genuine_extreme_ends
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃ Q₀:ActualNormalizedErnstPotentials H,∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      adm.orientation=Q₀.o ∧ adm.electric=Q₀.a ∧ adm.magnetic=Q₀.b ∧ adm.twist=Q₀.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    let ZΘ(i:I):=↥i.val
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
      (e:∀i:I,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ZΘ i))
      (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=ZΘ i) old (some i))
      (J₀:∀i:I,ℝ→ZΘ i→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      (∀i,OriginalTrueFourTerminalRimsOfThisPhysicalClockWithTheWholeSharpDeformationOfTheVerySameDegenerateModel Q₀ R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀ ∧
      ∃ (p₀:Bool×OrbitSpace H.flow H.outside)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle ZΘ j)),
        C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily adm U J₀ Q₀ p₀ j₀  :=by
 classical
 obtain ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J,fields,zero,matched,rest⟩:=c30rTod5_the_bare_original_spacetime_uses_the_exact_same_canonical_potential_triple_for_its_actual_ADM_and_its_whole_true_physical_filling H core z₀ τ
 let I:=edgeComponents R.sectionSet
 letI:Finite I:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
 have fill:=every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section adm U J matched
 refine ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J,fields,?_,zero,matched,rest⟩
 intro i
 obtain ⟨x,hx⟩:=i.property
 have ix:connectedComponent x=i.val:=hx
 let base:↥i.val:=⟨x,ix ▸ mem_connectedComponent⟩
 exact the_actual_same_fixed_four_terminal_clocks_and_their_zero_events_keep_the_complete_sharp_family_on_every_genuine_extreme_model adm Qe ae be te R P i (D i) (e i) (U i).time.t (J i) (fill i base) (fields i)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_bare_original_exterior_produces_its_one_canonical_Ernst_gauge_actual_global_temporal_clock_physical_filling_and_the_whole_sharp_metric_family_on_every_one_of_its_own_genuine_extreme_ends
