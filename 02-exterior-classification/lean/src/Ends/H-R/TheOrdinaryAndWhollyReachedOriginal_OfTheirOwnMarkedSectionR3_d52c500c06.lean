import C30RSeatEndsTheOneActualProperOriginalSectionOwnsAllItsOrdinaryWhollyReachedAndPartlyMissingPhysicalSourcePacketsAndCoversTheWholeNormalizedStokesSupportInTheirCorrectSeparatedLabelsR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(up:Bool)
 (D:PhysicalReferenceForOneOriginalMark R c)(p:OriginalSameNativeOrdinarySourcePacket R c up D):
 ∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}:=by
 obtain ⟨ch,u,V,N,ε,ep,da,man,ps,us,vs,bound,rb,rg,pos,act,room,heights,angle,sign,inj,forward⟩:=p
 exact inj

theorem one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(p:OriginalAttainedMarkedPhysicalCountingSource R c φ A D):
 ∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}:=by
 obtain ⟨d,a,h,w,t,u,G,P,i,ar,ad,us,pf,ph,hp,wc,read,push,j0,rb,localInv,tc,gc,edge,val,covar,rg,one,last⟩:=p
 refine ⟨a,ar.1,le_of_eq us.symm,?_⟩
 intro z hz z' hz' eq
 have gg:G (z.1.val,z.2)=G (z'.1.val,z'.2):=(rg z hz).symm.trans ((congrArg Subtype.val eq).trans (rg z' hz'))
 have sw:(z.1.val,z.2)=(z'.1.val,z'.2):=@one (z.1.val,z.2) ⟨⟨z.1.property.1,hz⟩,mem_univ _⟩ (z'.1.val,z'.2) ⟨⟨z'.1.property.1,hz'⟩,mem_univ _⟩ gg
 exact Prod.ext (Subtype.ext (congrArg (fun b:ℝ×↥c.val=>b.1) sw)) (congrArg (fun b:ℝ×↥c.val=>b.2) sw)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section
#print axioms EMClassification.C30RSeatEnds.one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section
