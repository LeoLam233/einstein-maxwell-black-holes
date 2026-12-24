import C30RSeatEndsOriginalOriginAtlas
import C30RSeatEndsTrueSeparatedOriginsCarryTheirOwnSmoothAngularKillingIsometries
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In the paper's U=C case the COMPACT angle body used for actual null
normalization is made from the very same connected component of the
original finite section. Its image in the genuine separated bifurcation
locus is open, compact and connected, and is preserved by the actual
stationary action. The identification is by ORIGINAL affine-ray incidence,
not by equating a single-sheet cut point with its generally different foot. -/
theorem every_fully_attained_component_of_the_same_degree_one_section_is_one_genuine_open_compact_connected_material_body_in_the_actual_stationary_bifurcation_surface
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let D:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→D),
      H.IntrinsicMixedFiniteSectionMark E k ∧ IsOpen U ∧ IsOpenEmbedding b ∧
      (∀x:E,x.val.point∈H.HplusClosed∩H.HminusClosed→x∈U) ∧
      (∀s x,P s x∈U↔x∈U) ∧
      (∀x:U,∀o:D,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val↔o=b x) ∧
      ∀c:edgeComponents R.sectionSet,c.val⊆U→
       ∃j:↥c.val→D,IsOpenEmbedding j ∧ IsOpen (range j) ∧ IsCompact (range j) ∧ IsConnected (range j) ∧
         (∀x:↥c.val,∀o:D,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val↔o=j x) ∧
         (∀x:↥c.val,x.val.val.point∈H.HplusClosed∩H.HminusClosed→(j x).val=x.val.val) ∧
         (∀t x,∃z:↥c.val,z.val=P t x.val ∧ j z=H.originalDoubleKillingLabel t (j x)) ∧
         ∀s y,y∈range j→H.originalDoubleKillingLabel s y∈range j:=by
  classical
  intro E D
  obtain ⟨k,mk,_⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  obtain ⟨P,pc,p0,_,all⟩:=the_whole_R20_edge_has_a_true_equivariant_open_bifurcation_atlas_and_only_ordinary_angles_in_its_compact_complement R
  obtain ⟨_,U,b,ou,_,bc,bi,bo,db,pU,read,act,diag⟩:=all k mk
  have eb:IsOpenEmbedding b:=IsOpenEmbedding.of_continuous_injective_isOpenMap bc bi bo
  refine ⟨P,k,U,b,mk,ou,eb,db,pU,read,?_⟩
  intro c contained
  obtain ⟨l,cl⟩:=c.property
  obtain ⟨oc,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have cO:IsClopen c.val:=cl ▸ oc
  have cK:IsCompact c.val:=cl ▸ cc
  have cC:IsConnected c.val:=cl ▸ cn.1
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
  letI :ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp cC
  let i:=fun x:↥c.val=>(⟨x.val,contained x.property⟩:U)
  have ic:Continuous i:=continuous_subtype_val.subtype_mk _
  have io:IsOpenMap i:=by
    intro V vO
    have same:i '' V=(Subtype.val:U→E) ⁻¹' ((Subtype.val:↥c.val→E) '' V):=by
      ext y;constructor
      · rintro ⟨x,h,rfl⟩;exact ⟨x,h,rfl⟩
      · rintro ⟨x,h,hv⟩;exact ⟨x,h,Subtype.ext hv⟩
    rw [same];exact (cO.isOpen.isOpenMap_subtype_val V vO).preimage continuous_subtype_val
  have ie:IsOpenEmbedding i:=IsOpenEmbedding.of_continuous_injective_isOpenMap ic (fun _ _ e=>Subtype.ext (congrArg (Subtype.val:U→E) e)) io
  let j:=b∘i
  have op:IsOpenEmbedding j:=eb.comp ie
  have keeps(t:ℝ)(x:↥c.val):P t x.val∈c.val:=by
    let f:=fun r:ℝ=>P r x.val
    have fc:Continuous f:=pc.comp (continuous_id.prodMk continuous_const)
    have mem:x.val∈range f:=⟨0,p0 x.val⟩
    have tube:range f⊆connectedComponent x.val:=(isPreconnected_range fc).subset_connectedComponent mem
    exact cO.connectedComponent_subset x.property (tube ⟨t,rfl⟩)
  have equivariant(t:ℝ)(x:↥c.val):∃z:↥c.val,z.val=P t x.val ∧ j z=H.originalDoubleKillingLabel t (j x):=by
    let z:↥c.val:=⟨_,keeps t x⟩
    exact ⟨z,rfl,act (i x) t (i z) rfl⟩
  exact ⟨j,op,op.isOpen_range,isCompact_range op.continuous,isConnected_range op.continuous,
    fun x=>read (i x),fun x=>diag (i x),equivariant,by
      rintro t _ ⟨x,rfl⟩
      obtain ⟨z,_,v⟩:=equivariant t x
      exact ⟨z,v⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_fully_attained_component_of_the_same_degree_one_section_is_one_genuine_open_compact_connected_material_body_in_the_actual_stationary_bifurcation_surface