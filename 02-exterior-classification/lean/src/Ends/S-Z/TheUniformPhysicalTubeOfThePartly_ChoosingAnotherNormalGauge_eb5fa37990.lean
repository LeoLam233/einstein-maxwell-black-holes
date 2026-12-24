import C30RSeatEndsTheOneObserverChosenForTheOriginalCompactMaterialMiddleKeepsTheSameTwoSmoothAxisReadingsAlongWithItsActualSignedInverseAndTheWholePositiveQuadrant
import C30RSeatEndsTheSameActualTwoSignedMaterialArmsAndObserverNormalizedPositiveMiddleProduceOneEntireNamedPhysicalTubeOverTheirOriginalCompactComponentR2
import C30RSeatEndsTheSignedMiddleOfTheSameMarkedPhysicalComponentKeepsItsChosenObserverAndItsEntireNearbyPositiveNormalQuadrantInTheOriginalExteriorAtEveryAspectRatioR3
import C30RSeatEndsTheActualTwoArmNormalFieldsAreCorrectedReciprocallyByTheirOwnSmoothFactorsOnTheirRealMaterialTransitionsWithoutChangingEitherMissingEndR3
import C30RSeatEndsTheActualMaterialMiddleCarriesBothItsOnePhysicallyNormalizedSmoothObserverAndItsSignedUniformNormalSquareInExactlyThatObserversGaugeR5
import C30RSeatEndsOnOneActualPartlyMissingMarkedComponentTheMiddleAndBothOuterCompletionsMeetWithTheTruePositiveNormalFactorsOfOneAndTheSameOriginalMaterialSectionR3
import C30RSeatEndsOnTheEntireGenuineMixedFiniteEdgeTheOneOriginalStationaryActionIsAnAllTimeIsometryOfItsOwnSmoothPhysicalAngularMetricR4
import C30RSeatEndsTheActualPartlyMissingBoundaryOfTheOriginalSignedDegreeSectionOwnsItsTwoCompletedArmsAndAUniformLorentzNormalSquareOverTheEntireInvariantMiddle
import C30RSeatEndsBothCompletedArmsOfTheTrueOriginalPartlyMissingSectionPayTheirPositiveMaterialNormalTransitionsOnEveryOverlapForAnyOriginalObserverGaugeR4
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- A three-set cover of the same compact separated original component.
The middle is its own actual compact material normal exponential. Every
overlap with a completed arm uses precisely the same corrected future
and past normal vectors and hence the same actual normal geodesics.
The two completed arms have disjoint closures. -/
def ActualMixedComponentWithUniformNamedPhysicalTubeAndMiddleLegs {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ):Prop:=
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    ∃F:StationaryFlow ↥c.val,(∀s y,(F.eval s y).val=P s y.val) ∧
      ∃A:Bool→Set ↥c.val,∃W:Set ↥c.val,
      (∀i,IsOpen (A i) ∧ Subtype.val ⁻¹' K i⊆A i ∧ closure (A i)⊆Subtype.val ⁻¹' V i ∧
        IsCompact (closure (A i)) ∧ ∀s y,F.eval s y∈A i↔y∈A i) ∧ Disjoint (closure (A true)) (closure (A false)) ∧
      IsOpen W ∧ IsCompact (closure W) ∧ closure W⊆Subtype.val ⁻¹' U ∧ (∀s y,F.eval s y∈W↔y∈W) ∧
      (univ:Set ↥c.val)⊆A true∪(A false∪W) ∧
      ∃D L:Set X,IsOpen D ∧ IsCompact L ∧ closure D⊆L ∧
        (∀m:X,m∈D↔∃u:↥c.val,u∈W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m) ∧
        (∀m:X,m∈L↔∃u:↥c.val,u∈closure W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m) ∧
        (∀s m,m∈L→H.originalDoubleKillingLabel s m∈L) ∧
        ∃(O:Set M)(obs:(p:M)→TVec p)(h:X→ℝ),
          IsOpen O ∧ q '' L⊆O ∧ (∀m,0<h m) ∧ TrueMeasuredBoostSystem H B ∧
          (∀m,q m∈O→H.g (q m) (obs (q m)) ((B m).gaugedOutgoing (h m))= -1) ∧
          (let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
           let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
           ∃δ>0,∀m∈L,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,m)) ∧
          (∀m∈L,SameOriginalMaterialObserverLegReading H B h m) ∧
          ActualUniformNamedPhysicalNormalTube R c P k U b B h K V T a A W

theorem the_original_partly_missing_component_assembles_one_uniform_physical_normal_tube_with_the_actual_smooth_leg_readings_at_all_marked_points_of_its_own_compact_middle
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,
      (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
      let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
      ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
        IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
        (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
        (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
        ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,
         (c.val∩U).Nonempty→(c.val\U).Nonempty→
          ∃T a κ:ℝ,0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y∈c.val,P T y=y) ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ActualMixedComponentWithUniformNamedPhysicalTubeAndMiddleLegs R c P k U b B K V T a :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,components⟩:=
    the_original_partly_missing_component_itself_supplies_its_compact_material_middle_and_both_positively_matching_normal_exponentials_in_the_same_registered_cover H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,?_⟩
  intro c present missing
  obtain ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,mid,sides⟩:=components c present missing
  refine ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,?_⟩
  obtain ⟨F,fr,A,W,side,sep,wo,wc,wu,wi,wcov,D,L,do',lc,dl,dread,lread,li,_⟩:=mid
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let q:=fun m:X=>m.val.point
  obtain ⟨O,obs,h,oo,oco,ws,_,hp,unit,system,leg,square,positive⟩:=
    the_same_original_observer_that_produces_the_signed_physical_inverse_and_independent_positive_quadrant_keeps_both_its_native_smooth_normal_leg_readings_on_the_whole_compact_middle H L lc B
  refine ⟨F,fr,A,W,side,sep,wo,wc,wu,wi,wcov,D,L,do',lc,dl,dread,lread,li,O,obs,h,oo,oco,hp,system,unit,square,leg,?_⟩
  apply the_two_physical_calibrated_arms_and_their_genuine_material_middle_produce_one_uniform_named_normal_flight_on_the_whole_original_compact_component R c P k U uo b dyn.continuousOrigin B h K V T a A W (fun s=>(side s).1) (fun s=>(side s).2.2.1) sep wo wu wcov L lread positive
  intro up
  obtain ⟨kc,kv,vo,vc,ord,inv,arm⟩:=sides up
  refine ⟨kc,kv,vo,ord,vc,inv,?_⟩
  let E:=edgeOf R.sectionSet
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space E:=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ch,γ,man,_⟩:=the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region R
  letI :ChartedSpace RealAnglePlane E:=ch
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  letI :SecondCountableTopology E:=ChartedSpace.secondCountable_of_sigmaCompact RealAnglePlane (M:=E)
  letI :SecondCountableTopology ↥(V up):=inferInstanceAs (SecondCountableTopology ↥(show Set E from V up))
  let w:↥(V up)→↥c.val:=fun y=>⟨y.val,vc y.property⟩
  let seam:=w ⁻¹' (closure (A up)∩closure W)
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  obtain ⟨sc,so,si,_⟩:=the_closed_angular_transition_inside_one_genuine_arm_is_compact_and_wholly_contained_in_the_open_preimage_of_the_actual_observer_under_the_original_registered_footpoint c.val U (V up) vc uo b dyn.continuousOrigin q qc (A up) W (side up).2.2.2.1 (side up).2.2.1 wu L lread O oo oco
  exact the_one_genuine_completed_arm_can_be_normalized_on_its_whole_original_compact_material_seam_in_the_gauge_of_the_same_physical_observer R P k U b up (V up) inv T a B obs ws h hp O unit seam sc so si arm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_partly_missing_component_assembles_one_uniform_physical_normal_tube_with_the_actual_smooth_leg_readings_at_all_marked_points_of_its_own_compact_middle
