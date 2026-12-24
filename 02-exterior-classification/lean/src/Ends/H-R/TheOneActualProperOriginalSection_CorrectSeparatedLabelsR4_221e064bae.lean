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

def OriginalSameNativeOrdinarySourcePacket {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(up:Bool)(D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 let C:=c.val;let Q:=if up then H else H.horizonTimeReverse
    let q:=fun y:C=>y.val.val.point
    ∃(ch:ChartedSpace (ℝ×ℝ) C)(u:C→ℝ)
      (V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w))(ε:ℝ),
      letI :ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let I4:=RModel.prod A
      let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
      0<ε ∧ D.a≤ε ∧ IsManifold I ∞ C ∧ ContMDiff A I ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) ∧
      ContMDiff I RModel ∞ u ∧ ContMDiff A STModel ∞ V ∧ (∀y,V (u y,y)=q y) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (x.1.val,(0,x.2))∈H.outside,
        D.b x=H.actualOrbitProjection ⟨J (x.1.val,(0,x.2)),hx⟩) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J (x.1.val,(D.h (x.1.val,x.2),x.2))) ∧
      (∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) ∧
      (∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,D.P.eval s w.2))=
        H.flow.eval (orientedStationaryTime up s) (J (r,w))) ∧
      (∃d>0,∀r∈Ioo (-d) d,∀y:C,∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧
        (∀z∈U.source,ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ U.symm (J z))) ∧
      (∀y:C,D.h (0,y)=u y ∧ ContinuousWithinAt D.h (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y) ∧
        (let e:=chartAt (ℝ×ℝ) y;∃b:ℝ×(ℝ×ℝ)→ℝ,b (0,e y)=u y ∧ ContDiffAt ℝ ∞ b (0,e y) ∧
          ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→D.h z=b (z.1,e z.2))) ∧
      NativePureAngleAreaAndItsMovingJacobian H q D.P ∧
      (∀y:C,let E:=ℝ×(ℝ×ℝ);let e:=chartAt (ℝ×ℝ) y
            let K:=fun w:E×ℝ=>J (w.1.1,(w.2,e.symm w.1.2))
            NativeFiniteLabelMaterialSign R y.val K (((0:ℝ),e y),u y) ((0:E),1) (orientedStationaryTime up 1)) ∧
      (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
      ∀(B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
       (W:Set (ActualS1OriginalLabel H)),IsOpen W→(∀y:C,y.val.val∈W)→
        ∃d>0,d≤D.use ∧ ∀x:↥(Ioo (0:ℝ) D.a)×C,x.1.val<d→
          originalActualExteriorCanonicalInterior H.outside B (D.g x)∈W

def OriginalSameNativePartlyMissingSourcePacket {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 ∃(T a κ:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(d:ℝ),
      0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
      (∀s y,(F.eval s y).val=P s y.val) ∧ (∀y,F.eval T y=y) ∧ 0<d ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
      (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
          H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
          0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
      (∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val) ∧
      ∃ε>0,ε≤d ∧ ∃(h:ℝ×↥c.val→ℝ)(g:ℝ×↥c.val→M),
       ContinuousOn h (Ioo 0 ε×ˢuniv) ∧ ContinuousOn g (Ico 0 ε×ˢuniv) ∧
       (∀y,g (0,y)=y.val.val.point) ∧
       (∀z∈Ioo 0 ε×ˢuniv,g z=H.flow.eval (h z) (G ((z.1,z.1),F.eval (-(h z)) z.2)) ∧
         g z∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ ∀t:ℝ,H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet) ↔ t=h z) ∧
       (∀y:↥c.val,∀N∈𝓝 y,∀a'>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀q:H.outside,l.point=q.val→q∈R.sectionSet→∃r∈Ioo (0:ℝ) (min ε a'),∃u∈N,g (r,u)=q.val) ∧
       D.P=F ∧ D.h=h ∧ D.use≤ε ∧ D.a≤d ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<D.use→(D.g z).val=g (z.1.val,z.2))

/-- All three alternatives use the same R20, the same U of actual origins,
and exactly the packet that owns the original positive source g on the
selected component. In particular b is that actual material zero-time map,
not an independently locally invertible replacement. -/
def OriginalConcreteSourceOfItsMarkedComponent
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(U:Set (edgeOf R.sectionSet))
 (b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 (∃up:Bool,(∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ OriginalSameNativeOrdinarySourcePacket R c up D) ∨
 (∃contained:c.val⊆U,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,contained y.property⟩) B D) ∨
 ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧ OriginalSameNativePartlyMissingSourcePacket R c P D)

/-- The support is that of the actual test in the signed-degree-one proof,
not just a neighbourhood of each separate boundary mark. Its whole pullback
outside the compact and old AF remainder is covered by the real recuts
of these same physically certified packets. This precedes, and does not
assume, the unit count of the zero-time reference fibre. -/
theorem the_actual_original_proper_degree_section_has_one_owned_material_packet_for_each_original_component_and_its_actual_unit_Stokes_test_is_wholly_covered_in_the_same_labels_and_same_sources
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
  let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
  ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   (∀m:U,∀n:X,H.OriginalSignedCutRayOrigin (k m.val).1 (k m.val).2 n.val↔n=b m) ∧
   (∀m:U,∀s,∀z:U,z.val=P s m.val→b z=H.originalDoubleKillingLabel s (b m)) ∧
   ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c),
    (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
    OriginalWholeStokesSupportOnItsMarkedPhysicalRoster R D:=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,dyn,orig,act,B,parts⟩:=
   the_partly_missing_components_of_the_one_original_proper_section_supply_their_actual_counting_packets_with_the_same_native_zero_time_writers_and_all_angle_recuts H core z₀
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
 have one(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c, OriginalConcreteSourceOfItsMarkedComponent R P U b B c D:=by
   by_cases whole:c.val⊆U
   · obtain ⟨D,read⟩:=a_wholly_reached_component_of_the_same_exact_partial_origin_atlas_owns_the_actual_counting_reference_of_its_true_material_origins R x hx P k U b dyn orig act B c whole
     exact ⟨D,Or.inr (Or.inl ⟨whole,read⟩)⟩
   · have miss:(c.val\U).Nonempty:=by
       by_contra h
       exact whole (fun y hy=>by by_contra no; exact h ⟨y,hy,no⟩)
     rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with hit|⟨up,ord⟩
     · obtain ⟨y,yc,yd⟩:=hit
       have seen:(c.val∩U).Nonempty:=⟨y,yc,du yd⟩
       obtain ⟨T,a,κ,F,G,d,tp,aa,kp,eq,lift,fr,clock,dp,inside,fly,axis,patch,ε,ep,ed,h,g,hc,gc,rim,val,cv,D,own⟩:=parts c seen miss
       refine ⟨D,Or.inr (Or.inr ⟨seen,miss,?_⟩)⟩
       exact ⟨T,a,κ,F,G,d,tp,aa,kp,eq,lift,fr,clock,dp,inside,fly,axis,patch,ε,ep,ed,h,g,hc,gc,rim,val,cv,own⟩
     · obtain ⟨D,pure⟩:=a_pure_original_component_owns_one_counted_packet_its_two_actual_spacetime_inverses_and_the_forward_separated_ownership_of_the_entire_positive_section R c up ord
       exact ⟨D,Or.inl ⟨up,ord,pure⟩⟩
 choose D cert using one
 exact ⟨R,onto,P,k,U,b,uo,du,dyn,orig,act,B,D,cert,the_same_physical_source_roster_places_the_entire_true_Stokes_test_support_at_arbitrarily_deep_real_material_points_of_every_label_and_owns_each_contributing_point_exactly_once_as_a_label R D⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_proper_degree_section_has_one_owned_material_packet_for_each_original_component_and_its_actual_unit_Stokes_test_is_wholly_covered_in_the_same_labels_and_same_sources
