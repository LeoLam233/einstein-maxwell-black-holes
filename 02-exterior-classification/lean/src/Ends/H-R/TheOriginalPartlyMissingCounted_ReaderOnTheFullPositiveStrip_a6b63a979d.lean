import C30RSeatEndsTheBareSignedDegreeSectionKeepsTheMeasuredNormalSectorsAndTheLiteralZeroTimeClockOfEachSamePartlyMissingMaterialReferenceWhilePayingItsGenuineStokesPrices
import C30RSeatEndsTheSameMarkedMixedAngleIsometryAndItsMeasuredTwoNormalSourceRetainTheExactIntegralPacketAndItsPhysicalInjectivityR2
import C30RSeatEndsTheSamePartiallyReachedPhysicalCountingReferenceHasItsActualSmoothFourDimensionalZeroTimeWriterAndTrueSpacetimeInverseAllAroundItsOriginalAngularBodyR2
import C30RSeatEndsTheGenuinePartialOriginalDegreeTubeHasActualTimelikeLogColumnsOnBothOrdinaryArmsAndOnItsMiddleAndAFutureOrientedColumnAtItsRealDoubleMarkR3
import C30RSeatEndsTheTrueRegularTimeZeroGermsAndOneActualFutureDoubleAnchorPayTheWholeCompactMaterialTimeStripInEveryRealStationaryTimeR2
import C30RSeatEndsTheSameGenuineTimelikeLogarithmicMaterialTubeOfAMixedComponentPaysItsWholeNativeDegreeIntegralOnEverySmallerStripWithoutAnyAdditionalHeightOrJacobianDataR5
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge MeasureTheory
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)

private theorem thisSaturatedEndFutureOpen(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem thisOrdinarySignAvoidsDouble {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ thisSaturatedEndFutureOpen H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=thisSaturatedEndFutureOpen H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩



/-- The chart here is the restriction of the measured atlas already chosen on the
original finite edge of R. All the readers below use this very same positive writer G. -/
def OriginalOwnedFutureMeasuredPartialEndModel {H:ClassificationInput (M:=M) (S:=S)}
 (R:OriginalC30RSignedDegreeSection H) (c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c) [ChartedSpace Ω (edgeOf R.sectionSet)]:Prop:=
 let C:=↥c.val
 ∃co:IsOpen c.val,let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 ∃(T a κ:ℝ)(F:StationaryFlow C)(G:Ω×C→M)(d:ℝ),
 IsManifold I₂ ∞ C ∧ 0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ 0<d ∧
 D.P=F ∧ D.a≤d ∧ (∀y,F.eval T y=y) ∧ (∀s y,(F.eval s y).val=P s y.val) ∧
 ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>F.eval z.1 z.2) ∧
 (∀z:U,z.val∈c.val→let m:=b z; let p:=m.val.point
       H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
         H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u) ∧
 (∀n∈truePositiveNormalSquare d,∀y:C,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
 (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
       H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
 (∀n∈truePositiveNormalSquare d,∀y:C,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
     0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
 (∀z:↥(Ioo (0:ℝ) D.a)×C,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
 OriginalMeasuredPartialSectorReaders R c P k U b B T a F G ∧
 (let J:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (G ((z.1,z.1),F.eval (-z.2.1) z.2.2))
  ∃δ>0,δ≤D.use ∧ ∀r∈Ioo (0:ℝ) δ,∀(t:ℝ)(y:C),
   let v:ℝ×ℝ×C:=(r,t,y);let L:=RModel.prod (RModel.prod I₂)
   (∃K:OpenPartialHomeomorph (ℝ×ℝ×C) M,v∈K.source ∧ J=ᶠ[𝓝 v]K ∧
      ContMDiffAt L STModel ∞ J v ∧ ContMDiffAt STModel L ∞ K.symm (J v)) ∧
   FutureCausal H.g H.timeDirection (J v) (velocity (fun s:ℝ=>J (r,s,y)) t))

theorem the_original_partly_missing_counted_components_of_the_bare_exterior_keep_the_same_measured_arms_and_their_own_future_directed_velocity_with_smooth_physical_inverses_on_every_time_slice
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
 ∀c:edgeComponents R.sectionSet,(c.val∩doubleEdgeOf R).Nonempty→(c.val\U).Nonempty→
  ∃D:PhysicalReferenceForOneOriginalMark R c,OriginalSameNativePartlyMissingSourcePacket R c P D ∧
   OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D ∧
   (∃s>0,s≤D.use ∧ Set.InjOn D.g {z|z.1.val<s}) ∧ ∃a>0,a≤D.use ∧
    ∀r:↥(Ioo (0:ℝ) D.a),r.val<a→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,carry,B,ch,man,ord,whole,parts⟩:=
   the_actual_partial_source_remembers_the_same_counted_packet_global_material_injectivity_and_its_fully_measured_original_angular_isometry H core z₀
 let E:=edgeOf R.sectionSet
 letI:ChartedSpace Ω E:=ch
 letI:IsManifold I₂ ∞ E:=man
 refine ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,carry,B,ch,man,ord,whole,?_⟩
 intro c crossed missing
 obtain ⟨y₀,yc,yd⟩:=crossed
 let C:=↥c.val
 let anchor:C:=⟨y₀,yc⟩
 have seen:(c.val∩U).Nonempty:=⟨y₀,yc,du yd⟩
 obtain ⟨co,A,μ,T,a,κ,F,G,d,D,mc,tp,gt,kp,rate,dp,ax,fix,fr,pD,ad,ps,fw,bw,fin,measure,den,iso,cnt,doc,move,all,zeroRef,hc,graph,sameTag,original,one,pack⟩:=parts c seen missing
 let room:TopologicalSpace.Opens E:=⟨c.val,co⟩
 letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω room)
 letI:IsManifold I₂ ∞ C:=mc
 letI:MeasurableSpace C:=borel C;letI:BorelSpace C:=⟨rfl⟩
 obtain ⟨l,cl⟩:=c.property
 obtain ⟨_,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
 letI:CompactSpace C:=isCompact_iff_compactSpace.mp (show IsCompact c.val from cl ▸ cc)
 letI:ConnectedSpace C:=isConnected_iff_connectedSpace.mp (show IsConnected c.val from cl ▸ cn.1)
 have special(z:E)(s:Bool)(hz:z.val.point∈(if s then H.Hplus else H.Hminus)):z∉doubleEdgeOf R:=(thisOrdinarySignAvoidsDouble R dyn.mark z s hz).2
 have orow(s:Bool)(z:E)(hz:z.val.point∈(if s then H.Hplus else H.Hminus)):=ord z (special z s hz)
 have old(s:Bool):anchor.val.val.point∉(if s then H.Hplus else H.Hminus):=fun h=>special anchor.val s h yd
 let J:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (G ((z.1,z.1),F.eval (-z.2.1) z.2.2))
 obtain ⟨act,invs⟩:=the_same_partially_missing_material_and_ordinary_counting_reference_has_its_own_genuine_physical_inverse_and_smooth_four_dimensional_writer_near_the_whole_zero_time_angular_body R c P k U b B T a F G co κ d kp dp move orow pack sameTag
 obtain ⟨neg,future⟩:=the_true_logarithm_on_a_partially_missing_original_component_with_its_two_named_ordinary_arms_is_timelike_on_the_whole_material_body_and_future_at_its_actual_double_label R c P k U b B T a F G κ d kp dp move pack anchor old
 obtain ⟨δ,pδ,duse,strip⟩:=the_original_regular_zero_time_tube_with_its_actual_timelike_rays_and_one_future_material_mark_has_the_original_future_conormal_orientation_everywhere_in_its_entire_stationary_strip H F ps J D.use D.positive (fun r _=>act r) isPreconnected_univ anchor invs neg future
 have pp:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>D.P.eval z.1 z.2):=pD.symm ▸ ps
 have kept:OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D:=
   ⟨co,T,a,κ,F,G,d,mc,tp,gt,kp,rate,dp,pD,ad,fix,fr,ps,ax,doc,move,all,zeroRef,pack,δ,pδ,duse,strip⟩
 refine ⟨D,original,kept,one,δ,pδ,duse,?_⟩
 apply the_one_true_mixed_logarithmic_tube_with_its_own_native_time_column_and_continuous_marked_section_pays_the_entire_normalized_stokes_test_on_each_smaller_original_strip R D (inferInstanceAs (ChartedSpace Ω room)) δ duse J A μ mc fw bw fin measure den (pD.symm ▸ iso) (pD.symm ▸ cnt) pp
 · exact hc.mono (fun z hz=>⟨⟨hz.1,hz.2.trans_le duse⟩,mem_univ _⟩)
 · intro z hz;exact graph z (hz.trans_le duse)
 · intro z hz
   obtain ⟨p,hp,bp⟩:=zeroRef z
   refine ⟨p,?_,bp⟩
   simpa only [J,neg_zero,F.zero,H.flow.zero] using hp
 · exact fun r hr t y=>(strip r hr t y).1
 · intro r hr s v;rw [pD];exact act r s v
 · exact fun r hr t y=>(strip r hr t y).2
theorem OriginalOwnedFutureMeasuredPartialEndModel.toMeasured {H:ClassificationInput (M:=M) (S:=S)}
 {R:OriginalC30RSignedDegreeSection H}{c:edgeComponents R.sectionSet}
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 {B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val}
 {D:PhysicalReferenceForOneOriginalMark R c}[ChartedSpace Ω (edgeOf R.sectionSet)]
 (m:OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D):
 OriginalOwnedMeasuredPartialEndModel R c P k U b B D:=by
 obtain ⟨co,T,a,κ,F,G,d,mc,tp,gt,kp,rate,dp,pD,ad,fix,fr,ps,ax,doc,move,all,zeroRef,pack,_⟩:=m
 exact ⟨co,T,a,κ,F,G,d,mc,tp,gt,kp,rate,dp,pD,ad,fix,fr,ps,ax,doc,move,all,zeroRef,pack⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_partly_missing_counted_components_of_the_bare_exterior_keep_the_same_measured_arms_and_their_own_future_directed_velocity_with_smooth_physical_inverses_on_every_time_slice
#print axioms EMClassification.C30RSeatEnds.OriginalOwnedFutureMeasuredPartialEndModel.toMeasured
