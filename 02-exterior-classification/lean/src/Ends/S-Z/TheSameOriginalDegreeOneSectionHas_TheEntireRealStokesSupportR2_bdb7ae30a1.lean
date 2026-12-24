import C30RSeatEndsTheOrdinaryAndWhollyReachedOriginalCountingPacketsRetainAOneToOneMaterialSourceOnOnePositivePhysicalWidthOfTheirOwnMarkedSectionR3
import C30RSeatEndsEveryPartlyMissingComponentOfTheOriginalDegreeOneSectionOwnsOneAndTheSameZeroTimeReferenceAndGloballyInjectiveMaterialSectionSourceOnItsEntireActualAngularBodyR2
import C30RSeatEndsEveryPartlyMissingComponentOfTheBareOriginalProperSectionSuppliesItsOwnActualZeroTimeReferenceCountingPacketAndTheSameAllAngleStationaryRecutWithNoSuppliedLocalInverses
import C30RSeatEndsTheFullyReachedAndOrdinaryComponentsUseTheSameExactOriginAtlasAsThePartlyMissingComponentsToGiveOnePhysicalReferenceRosterAndTheOriginalCompactExcludedCoreR2
import C30RSeatEndsTheOneOriginalCountingRosterPutsTheEntireActualNormalizedStokesSupportInTheOwnLabelledSectionChartsAtEveryDeepPhysicalReferencePointIncludingTheTrueCompactAndRemoteExclusionsR4
import C30RSeatEndsEachPureOriginalCountedSourceKeepsTheSameSignedSpacetimeInversesAndItsWholeSeparatedForwardOwnershipOverTheNativeAngularComponentR7
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

theorem the_actual_Stokes_test_of_one_original_proper_section_is_wholly_owned_by_the_correct_marked_one_to_one_material_sources_of_all_its_pure_fully_reached_and_partly_missing_components
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
  let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
  ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   (∀m:U,∀n:X,H.OriginalSignedCutRayOrigin (k m.val).1 (k m.val).2 n.val↔n=b m) ∧
   (∀m:U,∀s,∀z:U,z.val=P s m.val→b z=H.originalDoubleKillingLabel s (b m)) ∧
   ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c),
    (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
    (∀c,∃s>0,s≤(D c).use ∧ Set.InjOn (D c).g {z|z.1.val<s}) ∧
    OriginalWholeStokesSupportOnItsMarkedPhysicalRoster R D:=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,dyn,orig,act,B,parts⟩:=
   each_partly_missing_component_of_the_actual_original_section_has_the_same_zero_time_packet_and_a_genuinely_one_to_one_full_positive_source_of_its_old_section H core z₀
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
 have one(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c, OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧ ∃s>0,s≤D.use ∧ Set.InjOn D.g {z|z.1.val<s}:=by
   by_cases whole:c.val⊆U
   · obtain ⟨D,read⟩:=a_wholly_reached_component_of_the_same_exact_partial_origin_atlas_owns_the_actual_counting_reference_of_its_true_material_origins R x hx P k U b dyn orig act B c whole
     exact ⟨D,Or.inr (Or.inl ⟨whole,read⟩),one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c _ B D read⟩
   · have miss:(c.val\U).Nonempty:=by
       by_contra h
       exact whole (fun y hy=>by by_contra no; exact h ⟨y,hy,no⟩)
     rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with hit|⟨up,ord⟩
     · obtain ⟨y,yc,yd⟩:=hit
       have seen:(c.val∩U).Nonempty:=⟨y,yc,du yd⟩
       obtain ⟨D,paid,inj⟩:=parts c seen miss
       exact ⟨D,Or.inr (Or.inr ⟨seen,miss,paid⟩),inj⟩
     · obtain ⟨D,pure⟩:=a_pure_original_component_owns_one_counted_packet_its_two_actual_spacetime_inverses_and_the_forward_separated_ownership_of_the_entire_positive_section R c up ord
       exact ⟨D,Or.inl ⟨up,ord,pure⟩,one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c up D pure⟩
 choose D cert inj using one
 exact ⟨R,onto,P,k,U,b,uo,du,dyn,orig,act,B,D,cert,inj,the_same_physical_source_roster_places_the_entire_true_Stokes_test_support_at_arbitrarily_deep_real_material_points_of_every_label_and_owns_each_contributing_point_exactly_once_as_a_label R D⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_Stokes_test_of_one_original_proper_section_is_wholly_owned_by_the_correct_marked_one_to_one_material_sources_of_all_its_pure_fully_reached_and_partly_missing_components
