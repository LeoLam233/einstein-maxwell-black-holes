import C30RSeatEndsTheActualMarkedOriginOnTheMeasuredComponentWritesItsOwnSmoothReciprocalAngleWithTheOriginalTwoNormalFootOfThatVeryDoubleLabelR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)

/-- Restriction to the actual connected body retains the very same marked origin
and the smooth angular reader used by its own measured atlas. Outside the
attained open set the arbitrary values of the partial chart are never used. -/
theorem the_same_open_material_origin_on_the_actual_measured_component_keeps_both_its_reciprocal_topological_tag_and_its_own_smooth_physical_cut_reader
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
 (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding b)
 (q:edgeOf R.sectionSet→M)(actual:∀z:U,q z.val=(b z).val.point)
 (c:edgeComponents R.sectionSet)(co:IsOpen c.val)(meet:(c.val∩U).Nonempty)
 (middle:∀z:U,z.val∈c.val→witnessedPhysicalAngularReader q z.val):
 let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
 letI:ChartedSpace Ω ↥c.val:=inferInstanceAs (ChartedSpace Ω room)
 ∃tag:↥c.val→H.originalPhysicalSeparatedDoubleSurface,∀y:↥c.val,∀hy:y.val∈U,
  tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧ witnessedPhysicalAngularReader (fun z:↥c.val=>(tag z).val.point) y:=by
 classical
 intro room
 letI:ChartedSpace Ω ↥c.val:=inferInstanceAs (ChartedSpace Ω room)
 obtain ⟨p,pc,pu⟩:=meet
 letI:Nonempty U:=⟨⟨p,pu⟩⟩
 letI:Nonempty ↥c.val:=⟨⟨p,pc⟩⟩
 let C₀:=co.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:↥c.val→edgeOf R.sectionSet)
 let U₀:=uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:U→edgeOf R.sectionSet)
 let K:=emb.toOpenPartialHomeomorph b
 let T:=C₀.trans (U₀.symm.trans K)
 let tag:↥c.val→H.originalPhysicalSeparatedDoubleSurface:=T
 have csrc:C₀.source=univ:=co.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
 have usrc:U₀.source=univ:=uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
 have ksrc:K.source=univ:=emb.toOpenPartialHomeomorph_source _
 have ca(z:↥c.val):C₀ z=z.val:=congrFun (co.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
 have ua(z:U):U₀ z=z.val:=congrFun (uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
 have ka(z:U):K z=b z:=congrFun (emb.toOpenPartialHomeomorph_apply _) z
 have rs(z:U):U₀.symm z.val=z:=by rw [←ua z];exact U₀.left_inv (usrc.symm ▸ mem_univ z)
 have tagr(y:↥c.val)(h:y.val∈U):tag y=b ⟨y.val,h⟩:=by
   change K (U₀.symm (C₀ y))=_
   rw [ca,rs (⟨y.val,h⟩:U),ka]
 refine ⟨tag,?_⟩
 intro y hy
 let v:U:=⟨y.val,hy⟩
 have ut:y.val∈U₀.target:=by rw [←ua v];exact U₀.map_source (usrc.symm ▸ mem_univ v)
 have ku:U₀.symm (C₀ y)∈K.source:=ksrc.symm ▸ mem_univ _
 have u₁:y∈C₀.source:=csrc.symm ▸ mem_univ _
 have u₂:C₀ y∈U₀.target:=(ca y).symm ▸ ut
 have use:y∈T.source:=⟨u₁,u₂,ku⟩
 let iv:=fun z:↥c.val=>z.val
 have inc:ContMDiff I₂ I₂ ∞ iv:=contMDiff_subtype_val (U:=room)
 have ng:∀ᶠ w:↥c.val in 𝓝 y,w.val∈U:=continuous_subtype_val.continuousAt.preimage_mem_nhds (uo.mem_nhds hy)
 have same:(fun w:↥c.val=>(tag w).val.point)=ᶠ[𝓝 y] q∘iv:=by
   filter_upwards [ng] with w hw
   exact (congrArg (fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point) (tagr w hw)).trans (actual ⟨w.val,hw⟩).symm
 obtain ⟨smooth,w,rS,read⟩:=middle v y.property
 have sy:(tag y).val.point=q y.val:=same.self_of_nhds
 refine ⟨tagr y hy,⟨T,use,EventuallyEq.rfl⟩,(smooth.comp y (inc y)).congr_of_eventuallyEq same,w,?_,?_⟩
 · change ContMDiffAt STModel I₂ ∞ w (tag y).val.point
   rw [sy];exact rS
 · filter_upwards [inc.continuous.continuousAt.tendsto.eventually read,same] with z old eq
   change w (tag z).val.point=(chartAt Ω y) z
   rw [eq]
   exact old
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_open_material_origin_on_the_actual_measured_component_keeps_both_its_reciprocal_topological_tag_and_its_own_smooth_physical_cut_reader
