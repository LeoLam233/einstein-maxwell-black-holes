import C30RTod5BeforeChoosingAnyAngularReturnTheActualOriginalEndRosterCountsExactlyItsOwnUnnormalizedPhysicalReadersR2
import C30RTod5TheBareOriginalFutureAndExactCountingSheetRetainsItsGenuineMiddleTaggedPhysicalReaderOnThatSameChosenMeasuredAtlas
import C30RSeatEndsTheOriginalMarkedExteriorOwnsItsOnePhysicalAFLogarithmAllItsDisjointSingleInnerReferenceProductsAndTheTrueCompactComplementOfEveryLateTruncationR4
import C30RSeatEndsBeforeChoosingAnyPeriodTheSameGenuineOrdinaryMaterialReaderOwnsTheOriginalFullStationaryAngularActionItsPositivePhysicalScreenAndItsOwnEntireCountingPacketR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def C30RTod5TheSameCountingRosterHasItsFutureMeasuredPartlyMissingSectorsWithTheirActualMiddleAngles {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)) (U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c) : Prop :=
  ∃ ch:ChartedSpace RealAnglePlane (edgeOf R.sectionSet),letI : ChartedSpace RealAnglePlane (edgeOf R.sectionSet):=ch
  IsManifold 𝓘(ℝ,RealAnglePlane) ∞ (edgeOf R.sectionSet) ∧
  (∀ y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y) ∧
  ∀c:edgeComponents R.sectionSet,(¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))→
    (¬c.val⊆U)→OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B (D c) ∧
      C30RTod5ActualMeasuredPartialMiddleTag R c U b

theorem c30rTod5_the_original_actual_degree_and_native_log_roster_use_their_own_unperiodized_ordinary_angles_and_mixed_references_retaining_all_native_input_prices_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val),
 ∃D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
 (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
 (∀c,C30RTod5TruePreperiodOrdinaryAngleDataRetainingMixedPrices R P c (D c) ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ((∃all:c.val⊆U,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,all y.property⟩) B (D c)) ∨
      ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧ OriginalSameNativePartlyMissingSourcePacket R c P (D c))))) ∧
 C30RTod5TheSameCountingRosterHasItsFutureMeasuredPartlyMissingSectorsWithTheirActualMiddleAngles R P k U b B D ∧
 (∀i,∃s>0,s≤(D i).use ∧ InjOn (D i).g {z|z.1.val<s}) ∧
 (∀i,∃v>0,v≤(D i).use ∧ ∀r:↥(Ioo (0:ℝ) (D i).a),r.val<v→
   actualPositiveMaterialPricesForTheNormalizedSection R (D i) r) ∧
    let Q := OrbitSpace H.flow H.outside
    let I := edgeComponents R.sectionSet
    ∃ (r : ℝ) (_ : R.R<r) (t : I→ℝ),
    ∃ eOuter : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere),
    ∃ e : ∀ i : I,OpenPartialHomeomorph Q (ℝ×↥i.val),
      eOuter.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∧
      eOuter.target=Ioi (Real.log r) ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀ u:H.FarLabel,r<‖u.val‖→
        (eOuter (H.actualTailQuotient u)).1=Real.log ‖u.val‖ ∧
        (eOuter (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      (∀ i,t i∈Ioo (0:ℝ) (D i).a ∧
        (e i).source=(D i).b '' {z | z.1.val<t i} ∧
        (e i).target=Ioi (-Real.log (t i)) ×ˢ (univ : Set ↥i.val) ∧
        (∀ a, -Real.log (t i)<a→IsClosed {q:Q | q∈(e i).source ∧ a≤(e i q).1}) ∧
        ∀ a, -Real.log (t i)<a → ∀ y:↥i.val,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-a) ∧ (e i).symm (a,y)=(D i).b (z,y)) ∧
      Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
      (∀ i,Disjoint (e i).source eOuter.source) ∧
      ∃ b>Real.log r,
        (∀ a≥b,IsClosed {q:Q | q∈eOuter.source ∧ a≤(eOuter q).1}) ∧
        ∀ a≥b,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i) →
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ  :=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,ch,man,ordinary,_,parts⟩:=
   c30rTod5_the_same_original_future_counting_reference_retains_its_actual_middle_angle_inverse_and_its_genuine_source_prices H core z₀
 letI : ChartedSpace RealAnglePlane (edgeOf R.sectionSet):=ch
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
 have supply(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c,
    OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
    (C30RTod5TruePreperiodOrdinaryAngleDataRetainingMixedPrices R P c D ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ((∃all:c.val⊆U,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,all y.property⟩) B D) ∨
      ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧ OriginalSameNativePartlyMissingSourcePacket R c P D)))) ∧
    ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))→(¬c.val⊆U)→OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D ∧
      C30RTod5ActualMeasuredPartialMiddleTag R c U b) ∧
    (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
    ∃v>0,v≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
   by_cases pure:∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)
   · obtain ⟨up,ord⟩:=pure
     obtain ⟨D,ch,man,qs,ps,acct,pos,iso,area,native,u,V,N,ε,tube,ep,ea,ref,rooms⟩:=
       a_real_pure_ordinary_reference_of_the_original_degree_section_can_be_registered_before_any_angular_return_with_its_own_actual_metric_and_angular_stationary_label_at_every_time R dyn c up ord
     have data : C30RTod5TruePreperiodOrdinaryAngleDataRetainingMixedPrices R P c D :=
       ⟨up,ord,ch,man,qs,ps,acct,pos,iso,area,native,u,V,N,ε,tube,ep,ea,ref,rooms⟩
     refine ⟨D,Or.inl ⟨up,ord,native⟩,Or.inl data,(fun no _=>(no ⟨up,ord⟩).elim),?_,?_⟩
     · exact one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c up D native
     · exact the_same_genuine_ordinary_end_of_either_time_orientation_actually_produces_one_fully_paid_positive_radius_reader_on_every_smaller_strip_for_the_original_global_branch_integral R c up ord D native
   · by_cases whole:c.val⊆U
     · obtain ⟨D,source,paid⟩:=every_fully_attained_component_of_the_one_original_R20_origin_atlas_produces_its_own_registered_material_reference_and_full_positive_degree_prices R x hx P k U b dyn read act B c whole
       exact ⟨D,Or.inr (Or.inl ⟨whole,source⟩),Or.inr ⟨pure,Or.inl ⟨whole,source⟩⟩,(fun _ no=>(no whole).elim),one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c _ B D source,paid⟩
     · have miss:(c.val\U).Nonempty:=by
         by_contra h
         exact whole (fun y hy=>by by_contra no;exact h ⟨y,hy,no⟩)
       rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with ⟨y,yc,yd⟩|p
       · have seen:(c.val∩U).Nonempty:=⟨y,yc,du yd⟩
         obtain ⟨D,native,measured,mtag,inj,paid⟩:=parts c ⟨y,yc,yd⟩ miss
         exact ⟨D,Or.inr (Or.inr ⟨seen,miss,native⟩),Or.inr ⟨pure,Or.inr ⟨seen,miss,native⟩⟩,(fun _ _=>⟨measured,mtag⟩),inj,paid⟩
       · exact False.elim (pure p)
 choose D owned physical measured inj prices using supply
 obtain ⟨v,vu,joint,paid,K,comp,unit⟩:=the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references R D owned inj prices
 refine ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,physical,⟨ch,man,ordinary,measured⟩,inj,prices,?_⟩
 exact c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core R onto D v vu K comp
   (fun q qc qo=>(c30rTod5_original_unit_count_on_native_radius_pays_exact_subsingleton_native_source_branches D v q (unit q qc qo)).2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_original_actual_degree_and_native_log_roster_use_their_own_unperiodized_ordinary_angles_and_mixed_references_retaining_all_native_input_prices_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags

