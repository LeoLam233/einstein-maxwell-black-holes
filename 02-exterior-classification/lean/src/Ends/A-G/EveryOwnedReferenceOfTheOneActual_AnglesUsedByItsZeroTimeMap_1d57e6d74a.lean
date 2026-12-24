import C30RSeatEndsTheOneActualProperOriginalSectionOwnsAllItsOrdinaryWhollyReachedAndPartlyMissingPhysicalSourcePacketsAndCoversTheWholeNormalizedStokesSupportInTheirCorrectSeparatedLabelsR4
import C30RSeatEndsTheTrueStationaryAngularActionOnTheWholeOriginalDegreeSectionIsIndependentOfTheMaterialPhaseRepresentativeAndAgreesWithTheNativeMetricAreaAtlasOfEverySameMarkedComponent
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def OriginalCountedFlowOwnsItsNativeAngularArea {C:Type*}[TopologicalSpace C](P:StationaryFlow C):Prop:=
 let I:=𝓘(ℝ,RealAnglePlane);letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
 ∃(ch:ChartedSpace RealAnglePlane C)(A:ActualOriginalAngleMetricAtlas C)(ν:Measure C),
  letI :ChartedSpace RealAnglePlane C:=ch;let K:=𝓘(ℝ,LabelPlane)
  IsManifold I ∞ C ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
  (∀i,ContMDiffOn I K ∞ (A.chart i) (A.chart i).source) ∧
  (∀i,ContMDiffOn K I ∞ (A.chart i).symm (A.chart i).target) ∧
  IsFiniteMeasure ν ∧ (∀i,ν.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source) ∧
  (∀i y,y∈(A.chart i).target→0<A.realDensity i y) ∧
  (∀s,∃j:C≃ₜC,(∀y,j y=P.eval s y) ∧ A.Isometry j) ∧ SamePhysicalReferenceChartCount P.eval A ν

theorem each_physical_source_of_the_same_global_Stokes_roster_owns_the_true_native_angular_area_for_exactly_the_stationary_recut_used_in_its_own_reference
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)
 (carry:∀m:U,∀s,∀z:U,z.val=P s m.val→b z=H.originalDoubleKillingLabel s (b m))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (owned:OriginalConcreteSourceOfItsMarkedComponent R P U b B c D):OriginalCountedFlowOwnsItsNativeAngularArea D.P:=by
 classical
 have general (proj:∀s (y:↥c.val),(D.P.eval s y).val=P s y.val):OriginalCountedFlowOwnsItsNativeAngularArea D.P:=by
   obtain ⟨ch,A,ν,θ,man,read,motion,cr,inv,fin,area,price,iso,count⟩:=the_fixed_original_material_angular_dynamics_of_a_counting_packet_has_its_own_genuine_smooth_area_and_the_same_finite_native_recut_measure R dyn c
   have flow:θ.eval=D.P.eval:=by funext s y;exact Subtype.ext ((read s y).trans (proj s y).symm)
   rw [flow] at motion iso count
   exact ⟨ch,A,ν,man,motion,cr,inv,fin,area,price,iso,count⟩
 rcases owned with ⟨up,ord,p⟩|⟨contained,p⟩|⟨seen,miss,p⟩
 · obtain ⟨ch,u,V,N,ε,ep,da,man,ps,us,vs,bound,rb,rg,pos,act,room,heights,angle,sign,inj,forward⟩:=p
   obtain ⟨A,ν,fin,area,metric,price,cr,inv,iso,mp,count⟩:=angle
   exact ⟨ch,A,ν,man,ps,cr,inv,fin,area,price,iso,count⟩
 · obtain ⟨d,a,h,w,t,u,G,F,i,ar,ad,us,pf,ph,hp,wc,marks,push,rest⟩:=p
   apply general
   intro s y
   rw [pf]
   have stay:P s y.val∈c.val:=by
     obtain ⟨x,hx⟩:=c.property
     have orb:Continuous (fun t:ℝ=>P t y.val):=dyn.motion.comp (continuous_id.prodMk continuous_const)
     have along:range (fun t:ℝ=>P t y.val)⊆connectedComponent y.val:=(isPreconnected_range orb).subset_connectedComponent ⟨0,dyn.zero y.val⟩
     have copen:IsClopen c.val:=hx ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).1
     exact copen.connectedComponent_subset y.property (along ⟨s,rfl⟩)
   let z:U:=⟨P s y.val,contained stay⟩
   let v:U:=⟨y.val,contained y.property⟩
   let v':U:=⟨(F.eval s y).val,contained (F.eval s y).property⟩
   have x:b v'=b z:=(push s y).trans (carry v s z rfl).symm
   exact congrArg Subtype.val (dyn.originInjective x)
 · obtain ⟨T,a,κ,F,G,d,tp,aa,kp,eq,rate,read,period,dp,inside,fly,each,patch,ε,ep,ed,h,g,hc,gc,rim,val,cover,pf,_⟩:=p
   exact general (by rw [pf];exact read)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_physical_source_of_the_same_global_Stokes_roster_owns_the_true_native_angular_area_for_exactly_the_stationary_recut_used_in_its_own_reference
