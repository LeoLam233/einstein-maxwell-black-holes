import C30RSeatEndsTheActualNormalizedPartialTubeAndItsUnchangedSelectedSectionShareTheCountedPositiveReaderAndOneInjectivePhysicalSectorR2
import C30RSeatEndsTheVerySamePartlyMissingCountedPhysicalTubeOfTheOriginalDegreeSectionHasASmoothBalancedGaugeInItsActualMeasuredAtlasAndTheTwoArmsAndGenuineNormalMiddleOfItsOwnSpacetimeWriter
import C30RSeatEndsTheActualOriginTagOfAnOpenMeasuredComponentHasTheSameGenuineReciprocalPhysicalAngleAtEveryRegisteredMarkOfItsOwnBodyR2
import C30RSeatEndsTheFullyReachedAndOrdinaryComponentsUseTheSameExactOriginAtlasAsThePartlyMissingComponentsToGiveOnePhysicalReferenceRosterAndTheOriginalCompactExcludedCoreR2
import C30RSeatEndsTheChosenCountingTubeAndItsBifurcationOriginRegistryRetainTheirActualInvariantOpenDomainAndEveryReturnedNormalReadingForTheVerySameUniformRate
import C30RSeatEndsOneAndTheSameMeasuredAtlasOfTheOriginalCompactDegreeEdgeRetainsEverySmoothTimeMapOfItsGenuineAngularActionAndEachComponentsLocalUnitTest
import C30RSeatEndsEveryActuallyAttainedOriginOfThePartlyMissingMaterialComponentHasItsOriginalSmoothAngularReaderInTheSameMeasuredAtlasEvenOnOrdinaryOrbitsWhichNeverTouchADoubleMarkR3
import C30RSeatEndsTheActualGluedAngularGaugeOfAnOriginalPartlyMissingTubeIsSmoothInTheVerySameNativeMeasuredSectionAtlasUsingItsRealOrdinaryAndReachedReaders
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge MeasureTheory
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)

private theorem originalMixedLiveFuture(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem originalMixedSignNonDouble {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ originalMixedLiveFuture H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=originalMixedLiveFuture H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩



/-- Here the chart and the gauge are obtained on THE SAME signed-degree
section and THE SAME counted D. No smoothness of the balanced gauge,
material origin reader, or auxiliary angular-coordinate transitions is assumed. -/
theorem the_actual_partial_source_remembers_the_same_counted_packet_global_material_injectivity_and_its_fully_measured_original_angular_isometry
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀v:U,∀s,∀z:U,z.val=P s v.val→b z=H.originalDoubleKillingLabel s (b v)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(ch:ChartedSpace Ω E),letI:ChartedSpace Ω E:=ch
 IsManifold I₂ ∞ E ∧
 (∀y:E,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:E=>z.val.point) y) ∧
 (∀c:edgeComponents R.sectionSet,∀whole:c.val⊆U,∀p:SpaceModel,H.R<‖p‖→
     ∃D:PhysicalReferenceForOneOriginalMark R c,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,whole y.property⟩) B D) ∧
 ∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
  let C:=↥c.val
  ∃co:IsOpen c.val,let room:TopologicalSpace.Opens E:=⟨c.val,co⟩
  letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
  letI:MeasurableSpace C:=borel C;letI:BorelSpace C:=⟨rfl⟩
  ∃(A:ActualOriginalAngleMetricAtlas C)(μ:Measure C)(T a κ:ℝ)(F:StationaryFlow C)(G:Ω×C→M)(d:ℝ)
    (D:PhysicalReferenceForOneOriginalMark R c),
    IsManifold I₂ ∞ C ∧ 0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ 0<d ∧
    (∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
       H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
         H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u) ∧
    (∀y,F.eval T y=y) ∧ (∀s y,(F.eval s y).val=P s y.val) ∧ D.P=F ∧ D.a≤d ∧
    ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>F.eval z.1 z.2) ∧
    (∀l,ContMDiffOn I₂ 𝓘(ℝ,LabelPlane) ∞ (A.chart l) (A.chart l).source) ∧
    (∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) I₂ ∞ (A.chart l).symm (A.chart l).target) ∧
    IsFiniteMeasure μ ∧ (∀l,μ.restrict (A.chart l).source=(A.localMeasure l).restrict (A.chart l).source) ∧
    (∀l z,z∈(A.chart l).target→0<A.realDensity l z) ∧ (∀s,∃φ:C≃ₜC,(∀y,φ y=F.eval s y) ∧ A.Isometry φ) ∧ SamePhysicalReferenceChartCount F.eval A μ ∧
    (∀n∈truePositiveNormalSquare d,∀y:C,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
    (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
       H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
    (∀n∈truePositiveNormalSquare d,∀y:C,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
       0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
    (∀z:↥(Ioo (0:ℝ) D.a)×C,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
    ContinuousOn D.h (Ioo 0 D.use×ˢuniv) ∧
    (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<D.use→(D.g z).val=
      H.flow.eval (D.h (z.1.val,z.2)) (G ((z.1.val,z.1.val),F.eval (-(D.h (z.1.val,z.2))) z.2))) ∧
    (∃tag:C→X,∀y:C,∀hy:y.val∈U,tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧ witnessedPhysicalAngularReader (fun z:C=>(tag z).val.point) y) ∧
    OriginalSameNativePartlyMissingSourcePacket R c P D ∧ (∃s>0,s≤D.use ∧ Set.InjOn D.g {z|z.1.val<s}) ∧ OriginalMeasuredPartialSectorReaders R c P k U b B T a F G:=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,inside,ui,dyn,origin,carry,B,components⟩:=
   one_original_balanced_tube_and_its_actual_canonical_gauge_keep_their_own_counted_reference_its_exhaustive_recut_and_its_injective_material_source_simultaneously H core z₀
 let E:=edgeOf R.sectionSet
 let X:=H.originalPhysicalSeparatedDoubleSurface
 let q:E→M:=fun z=>if hz:z∈U then (b ⟨z,hz⟩).val.point else z.val.point
 have qr(z:U):q z.val=(b z).val.point:=by simp only [q,dif_pos z.property]
 obtain ⟨ch,man,ps,ord,dbl,angles⟩:=the_same_original_measured_degree_atlas_keeps_the_actual_smooth_stationary_maps_and_all_its_component_density_receipts_in_that_very_atlas R dyn uo inside origin
 letI:ChartedSpace Ω E:=ch
 letI:IsManifold I₂ ∞ E:=man
 refine ⟨R,onto,P,k,U,b,uo,inside,ui,dyn,origin,carry,B,ch,man,ord,(fun c whole p hr=>a_wholly_reached_component_of_the_same_exact_partial_origin_atlas_owns_the_actual_counting_reference_of_its_true_material_origins R p hr P k U b dyn origin carry B c whole),?_⟩
 intro c seen missing C
 obtain ⟨co,A,μ,θ,M₂,mθ,sθ,fw,back,finite,measure,positive,isom,changeMass⟩:=angles c
 let room:TopologicalSpace.Opens E:=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 letI:IsManifold I₂ ∞ C:=M₂
 letI:MeasurableSpace C:=borel C;letI:BorelSpace C:=⟨rfl⟩
 obtain ⟨T,a,κ,F,G,d,tp,gt,kp,rate,unit,fr,fix,fields,dp,ginc,move,all,pack,patches,ε,ep,ed,h,g,hc,gc,g0,values,cover,D,pD,hD,De,ad,rb,rg,one⟩:=components c seen missing
 have same:θ.eval=F.eval:=by funext s y;exact Subtype.ext ((mθ s y).trans (fr s y).symm)
 rw [same] at sθ isom changeMass
 have rgu(z:↥(Ioo (0:ℝ) D.a)×C)(rz:z.1.val<D.use): (D.g z).val=
      H.flow.eval (D.h (z.1.val,z.2)) (G ((z.1.val,z.1.val),F.eval (-(D.h (z.1.val,z.2))) z.2)):=by
   rw [hD];exact (rg z rz).trans (values (z.1.val,z.2) ⟨⟨z.1.property.1,rz.trans_le De⟩,mem_univ _⟩).1
 have hDc:ContinuousOn D.h (Ioo 0 D.use×ˢuniv):=hD.symm ▸ hc.mono (fun z hz=>⟨⟨hz.1.1,hz.1.2.trans_le De⟩,hz.2⟩)
 have ax(z:U)(cz:z.val∈c.val):let m:=b z;let p:=m.val.point
       H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧ H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u:=
   ⟨(fields z cz).1,fun u up=>⟨((fields z cz).2 u up).1,((fields z cz).2 u up).2.1⟩⟩
 have original:OriginalSameNativePartlyMissingSourcePacket R c P D:=
   ⟨T,a,κ,F,G,d,tp,gt,kp,rate,unit,fr,fix,dp,ginc,move,all,patches,ε,ep,ed,h,g,hc,gc,g0,values,cover,pD,hD,De,ad,rb,rg⟩
 obtain ⟨K,V,_,_,_,_,_,A₀,W,sides,_,wo,_,wu,_,union,L₀,L,_,lc,_,_,ll,_,O,obs,boost,_,_,hp,_,_,square,legs,Ur,write,arms,read₀,Z,K',η,f,ηp,_,_,_,views,cocycle,_,_,_,_,_,_,_,w,wc,normal,onArm,onMid,idG,_⟩:=pack
 have cut(x:U)(cx:x.val∈c.val):witnessedPhysicalAngularReader q x.val:=
   every_attained_original_angular_label_of_the_counted_mixed_component_has_a_smooth_physical_origin_and_its_genuine_inverse_reader_in_the_same_measured_edge R dyn uo ui origin carry c T a tp gt
      (fun y cy=>(fr T ⟨y,cy⟩).symm.trans (congrArg Subtype.val (fix ⟨y,cy⟩))) B
      (fun z cz=>⟨(fields z cz).1,((fields z cz).2 1 one_pos).2.2⟩) ps q qr (fun z hz=>dbl z hz q (fun y hy=>qr ⟨y,hy⟩)) ord x cx
 have single(s:Bool)(z:E)(hz:z∈V s):z∉doubleEdgeOf R:=(originalMixedSignNonDouble R dyn.mark z s ((arms s).2.2.2.1 z hz)).2
 have emb:IsOpenEmbedding b:=IsOpenEmbedding.of_continuous_injective_isOpenMap dyn.continuousOrigin dyn.originInjective dyn.originOpen
 have sameTag:=the_same_open_material_origin_on_the_actual_measured_component_keeps_both_its_reciprocal_topological_tag_and_its_own_smooth_physical_cut_reader R U uo b emb q qr c co seen cut
 refine ⟨co,A,μ,T,a,κ,F,G,d,D,M₂,tp,gt,kp,rate,dp,ax,fix,fr,pD,ad,sθ,fw,back,finite,measure,positive,isom,changeMass,ginc,move,all,rb,hDc,rgu,sameTag,original,one,?_⟩
 have ws:=the_native_angular_gauge_actually_used_by_an_original_partly_missing_tube_is_smooth_in_its_own_measured_component_atlas R c U uo b emb q qr ord cut co w V A₀ W (fun s=>(arms s).2.2.1) (fun s=>(sides s).1) wo union single onArm onMid
 refine ⟨A₀,V,W,boost,L,fun s=>⟨(sides s).1,(sides s).2.2.1⟩,wo,wu,union,hp,lc,ll,legs,Ur,write,?_,f,w,ws,views,idG⟩
 intro s
 obtain ⟨_,_,openV,o,vc,inv,flights,_,_⟩:=arms s
 exact ⟨openV,o,vc,inv,flights⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_partial_source_remembers_the_same_counted_packet_global_material_injectivity_and_its_fully_measured_original_angular_isometry
