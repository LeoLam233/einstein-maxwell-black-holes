import C30RSeatEndsAFullyReachedComponentOfTheOriginalSignedDegreeSectionPaysItsEntirePositiveMaterialStokesReaderOnTheVerySameOrderedTwoNormalReferenceAndMarkedSectionGermR4
import C30RSeatEndsEveryGenuinelyPartlyMissingInnerAngleOfTheOriginalSpacetimeHasOneUnchangedFullyPaidAndInjectivelyOwnedMarkedMaterialSourceR2
import C30RSeatEndsTheGenuinePurePhysicalReferencesOfBothTimeOrientationsAreFullyPaidInputsToTheOriginalGlobalStokesCountEvenForSpacelikeStationaryMotionR2
import C30RSeatEndsTheThreeActuallyOwnedPositiveReadersOfOneSignedDegreeSectionGiveItsLiteralGlobalUnitMaterialFibreAtASingleJointShrinkWithoutRechoosingAnyReference
import C30RSeatEndsTheSameOriginalDegreeOneSectionHasOneActualCountingRosterOfOneToOneMaterialSourcesInAllOrdinaryWhollyReachedAndPartlyMissingComponentsCoveringTheEntireRealStokesSupportR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This single exterior and its original marked cut determine one distinguished
source and one positive zero-time material branch over each sufficiently deep
interior target, regardless of the number or type of the horizon components
and regardless of whether their material origins are physically attained. -/
theorem the_original_spacetime_and_its_own_cofinal_cut_produce_one_genuine_signed_section_and_exactly_one_total_zero_time_material_branch_of_its_true_marked_inner_references
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c),
 (∀i,OriginalConcreteSourceOfItsMarkedComponent R P U b B i (D i)) ∧
 ∃v:∀c,↥(Ioo (0:ℝ) (D c).a),(∀c,(v c).val<(D c).use) ∧
  Function.Injective (fun z:((c:edgeComponents R.sectionSet)×{z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(v c).val})=>(D z.1).g z.2.val) ∧
  (∀c,actualPositiveMaterialPricesForTheNormalizedSection R (D c) (v c)) ∧
  ∃K:Set (OrbitSpace H.flow H.outside),IsCompact K ∧ ∀q:OrbitSpace H.flow H.outside,
    q∉K→q∉H.actualOrbitProjection '' ((Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R)→
    ∃!z:((c:edgeComponents R.sectionSet)×(↥(Ioo (0:ℝ) (D c).a)×↥c.val)),z.2.1.val<(v z.1).val ∧ (D z.1).b z.2=q:=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,ch,man,ordinary,_,parts⟩:=
   the_same_partly_missing_component_of_the_original_signed_degree_section_pays_its_physical_material_prices_and_keeps_its_own_injective_separated_source_packet H core z₀
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
 have supply(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c,
    OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
    (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
    ∃v>0,v≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
   by_cases whole:c.val⊆U
   · obtain ⟨D,source,paid⟩:=every_fully_attained_component_of_the_one_original_R20_origin_atlas_produces_its_own_registered_material_reference_and_full_positive_degree_prices R x hx P k U b dyn read act B c whole
     exact ⟨D,Or.inr (Or.inl ⟨whole,source⟩),one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c _ B D source,paid⟩
   · have miss:(c.val\U).Nonempty:=by
       by_contra h
       exact whole (fun y hy=>by by_contra no;exact h ⟨y,hy,no⟩)
     rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with hit|⟨up,ord⟩
     · obtain ⟨y,yc,yd⟩:=hit
       have seen:(c.val∩U).Nonempty:=⟨y,yc,du yd⟩
       have crossed:(c.val∩doubleEdgeOf R).Nonempty:=⟨y,yc,yd⟩
       obtain ⟨D,native,inj,paid⟩:=parts c crossed miss
       exact ⟨D,Or.inr (Or.inr ⟨seen,miss,native⟩),inj,paid⟩
     · obtain ⟨D,native⟩:=a_pure_original_component_owns_one_counted_packet_its_two_actual_spacetime_inverses_and_the_forward_separated_ownership_of_the_entire_positive_section R c up ord
       exact ⟨D,Or.inl ⟨up,ord,native⟩,one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c up D native,the_same_genuine_ordinary_end_of_either_time_orientation_actually_produces_one_fully_paid_positive_radius_reader_on_every_smaller_strip_for_the_original_global_branch_integral R c up ord D native⟩
 choose D owned inj prices using supply
 exact ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references R D owned inj prices⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_spacetime_and_its_own_cofinal_cut_produce_one_genuine_signed_section_and_exactly_one_total_zero_time_material_branch_of_its_true_marked_inner_references
