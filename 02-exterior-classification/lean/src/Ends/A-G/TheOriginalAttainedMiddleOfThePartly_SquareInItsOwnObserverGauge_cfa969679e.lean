import C30RSeatEndsBothTrueMissingStrataAndTheirEntireOriginalAttainedMiddleKeepDisjointCompactlyContainedOpenRoomsThroughTheWholeRealStationaryPeriodR2
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- All closures on the left are in the actual compact separated label component.
The new material body is in the true separated old angular origin space, through
the original b, and its four-dimensional square uses the actual Lorentz exponential. -/
def ActualSignedCompactMiddleNormalSquare {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (K V:Bool→Set (edgeOf R.sectionSet)):Prop:=
    let X:=H.originalPhysicalSeparatedDoubleSurface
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
        ∃h:X→ℝ,(∀m,0<h m) ∧ TrueMeasuredBoostSystem H B ∧
          let phase:=originalCornerNormalPhase (fun m:X=>m.val.point) (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
          let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
          ∃δ>0,∀m∈L,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,m)

theorem the_real_material_middle_between_the_two_missing_sides_carries_its_own_true_compact_invariant_origin_set_and_its_genuine_symmetric_normal_square
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(dyn:NativeMixedLabelDynamics R P k U b)
    (ou:IsOpen U)(iu:∀s y,P s y∈U↔y∈U)(act:∀v:U,∀s,∀z:U,z.val=P s v.val→b z=H.originalDoubleKillingLabel s (b v))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (T:ℝ)(tp:0<T)(per:∀y∈c.val,P T y=y)
    (K V:Bool→Set (edgeOf R.sectionSet))(ex:c.val\U=K true∪K false)
    (dis:Disjoint (V true) (V false))(kc:∀i,IsCompact (K i))(kv:∀i,K i⊆V i)
    (vo:∀i,IsOpen (V i))(vs:∀i s y,y∈V i→P s y∈V i):
    ActualSignedCompactMiddleNormalSquare R c P U b B K V:=by
  classical
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,cl⟩:=c.property
  have oc:IsOpen c.val:=cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).1.isOpen
  obtain ⟨F,read,A,W,side,sep,ow,cc,ci,iw,cov⟩:=the_two_missing_sets_of_a_partly_attained_original_component_have_a_disjoint_open_refinement_preserving_every_true_time_and_a_compactly_contained_wholly_material_middle R c P k U b dyn ou iu T tp per K V ex dis kc kv vo vs
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let Z:=↥(closure W)
  letI :CompactSpace Z:=isCompact_iff_compactSpace.mp cc
  let inc:Z→U:=fun z=>⟨z.val.val,ci z.property⟩
  have ic:Continuous inc:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let L:Set X:=range (b∘inc)
  have lc:IsCompact L:=isCompact_range (dyn.continuousOrigin.comp ic)
  let uw:Set U:=(Subtype.val:U→edgeOf R.sectionSet) ⁻¹' ((Subtype.val:↥c.val→edgeOf R.sectionSet) '' W)
  let D:Set X:=b '' uw
  have dow:IsOpen D:=dyn.originOpen _ ((oc.isOpenEmbedding_subtypeVal.isOpenMap W ow).preimage continuous_subtype_val)
  have dr(m:X):m∈D↔∃u:↥c.val,u∈W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m:=by
    constructor
    · rintro ⟨v,⟨u,uw',eq⟩,rfl⟩
      have hu:u.val∈U:=eq.symm ▸ v.property
      exact ⟨u,uw',hu,congrArg b (Subtype.ext eq)⟩
    · rintro ⟨u,uw',hu,rfl⟩
      exact ⟨⟨u.val,hu⟩,⟨u,uw',rfl⟩,rfl⟩
  have lread(m:X):m∈L↔∃u:↥c.val,u∈closure W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m:=by
    constructor
    · rintro ⟨z,rfl⟩;exact ⟨z.val,z.property,ci z.property,rfl⟩
    · rintro ⟨u,uw',hu,rfl⟩;exact ⟨⟨u,uw'⟩,rfl⟩
  have dl:D⊆L:=by
    intro m hm;obtain ⟨u,uw',hu,eq⟩:=(dr m).mp hm;exact (lread m).mpr ⟨u,subset_closure uw',hu,eq⟩
  have cf(s:ℝ):Continuous (F.eval s):=by
    have v:Continuous (fun y:↥c.val=>P s y.val):=dyn.motion.comp (continuous_const.prodMk continuous_subtype_val)
    have eq : (fun y:↥c.val=>(F.eval s y).val)=(fun y:↥c.val=>P s y.val):=funext (read s)
    rw [←eq] at v
    exact v.subtype_mk _
  have lin(s:ℝ)(m:X)(hm:m∈L):H.originalDoubleKillingLabel s m∈L:=by
    obtain ⟨u,hu,uin,rfl⟩:=(lread m).mp hm
    have old:W⊆(F.eval s) ⁻¹' closure W:=fun x hx=>subset_closure ((iw s x).mpr hx)
    have fW:F.eval s u∈closure W:=closure_minimal old (isClosed_closure.preimage (cf s)) hu
    have fu:(F.eval s u).val∈U:=ci fW
    exact (lread _).mpr ⟨F.eval s u,fW,fu,act ⟨u.val,uin⟩ s ⟨(F.eval s u).val,fu⟩ (read s u)⟩
  obtain ⟨h,hp,boost,normal⟩:=the_same_physical_observer_on_a_compact_material_corner_body_supplies_one_uniform_square_of_true_normal_inverse_rooms_in_its_own_gauge H L lc B
  exact ⟨F,read,A,W,side,sep,ow,cc,ci,iw,cov,D,L,dow,lc,closure_minimal dl lc.isClosed,dr,lread,lin,h,hp,boost,normal⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_material_middle_between_the_two_missing_sides_carries_its_own_true_compact_invariant_origin_set_and_its_genuine_symmetric_normal_square
