import C30RSeatEndsOneGenuineCornerChartOfTheMixedFiniteSectionHasIsometricSmoothChangesFromAllItsNearbyOrdinaryPiecesOnEitherFace
import C30RSeatEndsFiniteRindlerCover
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Both true faces use the SAME map to the original physical origin. -/
structure RealMixedCornerPiece {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(l:doubleEdgeOf R) where
  mark:H.ActualDoubleAxisMark l.val.val
  future:mark.room.ActualPhysicalFootChart true mark.side
  past:mark.room.ActualPhysicalFootChart false mark.side
  chartDomain:Set (edgeOf R.sectionSet)
  materialDomain:Set H.originalPhysicalSeparatedDoubleSurface
  domainOpen:IsOpen chartDomain
  materialOpen:IsOpen materialDomain
  angle:chartDomain≃ₜmaterialDomain
  origin:chartDomain
  atOrigin:origin.val=l.val
  trueOrigin:(angle origin).val.val=l.val.val
  active:Set chartDomain
  activeOpen:IsOpen active
  starts:origin∈active
  actual:∀x∈active,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 (angle x).val.val
  futureChange:∀x∈active,x.val.val.point∈H.Hplus→ChangesToTheSamePhysicalCornerOrigin R l.val mark chartDomain materialDomain angle true future x
  pastChange:∀x∈active,x.val.val.point∈H.Hminus→ChangesToTheSamePhysicalCornerOrigin R l.val mark chartDomain materialDomain angle false past x

private theorem real_mixed_corner_piece_exists
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (i:doubleEdgeOf R):Nonempty (RealMixedCornerPiece R k i):=by
  classical
  let l:=i.val
  let E:=edgeOf R.sectionSet
  obtain ⟨A,G,N,U,V,uo,vo,j,⟨u₀,zc,oc⟩,read⟩:=the_actual_R20_double_label_has_its_original_two_maximal_generator_origins R l i.property
  have center:u₀.val=l:=Subtype.ext zc
  let p:=l.val.point
  let π:=fun a:U=>a.val.val.point
  have anchors:Tendsto (fun a:U=>a.val.val) (𝓝 u₀) (𝓝 l.val):=zc ▸ (continuous_subtype_val.comp continuous_subtype_val).tendsto u₀
  have events:Tendsto π (𝓝 u₀) (𝓝 p):=OriginalExteriorSideGerm.point_continuous.continuousAt.tendsto.comp anchors
  have upper:=A.in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray true G
  have lower:=A.in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray false N
  have side:=A.the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label i.property
  have equiv:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
  have shared:∀ᶠ a:U in 𝓝 u₀,H.OriginalSignedCutRayOrigin (k a.val).1 (k a.val).2 (j a).val.val:=by
    filter_upwards [anchors.eventually side,events.eventually upper,events.eventually lower] with a germ g n
    let t:=a.val.val.point
    let o:=(j a).val.val
    have data:=mk a.val
    by_cases both:t∈H.HplusClosed∩H.HminusClosed
    · have sign:(k a.val).1=true:=data.2.1.mpr both.1
      have info:=(read a).2.2 both
      have same:o=a.val.val:=germ.2.2 _ info.1 info.2
      obtain ⟨A',phase⟩:=data.2.2.1 both
      change H.OriginalSignedCutRayOrigin (k a.val).1 (k a.val).2 o
      rw [same,sign,phase]
      exact ⟨both,A',equiv.refl _⟩
    · have choose:=data.2.2.2 both
      change H.OriginalSignedCutRayOrigin (k a.val).1 (k a.val).2 o
      cases b:(k a.val).1
      · rw [b] at choose
        have nu:t∉H.HplusClosed:=fun h=>Bool.noConfusion (b.symm.trans (data.2.1.mpr h))
        have low:t∈H.HminusClosed:=(edge _ a.val.property).resolve_left nu
        obtain ⟨ib,F,actual⟩:=((read a).2.1 low).1
        exact ⟨ib,F,equiv.trans actual (choose.2.2 _ ((n germ.1 low both).2.2 o F actual).1).2⟩
      · rw [b] at choose
        have high:t∈H.HplusClosed:=data.2.1.mp b
        obtain ⟨ib,F,actual⟩:=((read a).1 high).1
        exact ⟨ib,F,equiv.trans actual (choose.2.2 _ ((g germ.1 high both).2.2 o F actual).1).2⟩
  have pos:=the_ordinary_transition_to_this_supplied_genuine_corner_origin_patch_is_the_actual_label_transition R l A i.property U V uo j u₀ center true G (fun a h=>((read a).1 h).2)
  have neg:=the_ordinary_transition_to_this_supplied_genuine_corner_origin_patch_is_the_actual_label_transition R l A i.property U V uo j u₀ center false N (fun a h=>((read a).2.1 h).2)
  obtain ⟨T,pay,oT,inT⟩:=_root_.mem_nhds_iff.mp (shared.and (pos.and neg))
  exact ⟨⟨A,G,N,U,V,uo,vo,j,u₀,center,oc,T,oT,inT,fun x h=>(pay h).1,fun x h=>(pay h).2.1,fun x h=>(pay h).2.2⟩⟩

/-- C30R, L2169–2194. Take the saturation of the actual, finite, controlled
corner rooms, not the maximal incidence region as a black box. Every label
in this invariant U is now literally a finite-time translate of a point in
one of these original local rooms. At that point the isometric two-sided
ordinary comparisons are available. The material map is determined on all
of U by the same physical flow, even if the cut event itself is different
from its actual common-ray origin. -/
theorem the_real_marked_degree_section_owns_a_finite_two_sided_corner_atlas_and_every_label_in_its_original_invariant_open_saturation_is_read_in_a_true_translated_material_room
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(B:∀i:doubleEdgeOf R,RealMixedCornerPiece R k i)(F:Finset (doubleEdgeOf R)),
    Continuous (fun a:ℝ×E=>P a.1 a.2) ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
    H.IntrinsicMixedFiniteSectionMark E k ∧
    (∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k (P s x))) ∧
    ∃ (O U:Set E)(b:U→X),IsOpen O ∧ IsOpen U ∧ doubleEdgeOf R⊆O ∧ O⊆U ∧
      U=⋃s:ℝ,P s '' O ∧ IsCompact (Uᶜ:Set E) ∧ (∀s x,P s x∈U↔x∈U) ∧
      Continuous b ∧ Injective b ∧ IsOpenMap b ∧
      (∀x:U,∀o:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val↔o=b x) ∧
      (∀x:U,∀s,∀r:U,r.val=P s x.val→b r=H.originalDoubleKillingLabel s (b x)) ∧
      ∀x:U,∃i∈F,∃a:(B i).chartDomain,a∈(B i).active ∧ a.val∈O ∧
        ∃s:ℝ,P s a.val=x.val ∧ b x=H.originalDoubleKillingLabel s ((B i).angle a).val:=by
  classical
  intro E X
  obtain ⟨P,ct,z,g,body⟩:=the_whole_R20_edge_has_a_true_equivariant_open_bifurcation_atlas_and_only_ordinary_angles_in_its_compact_complement R
  obtain ⟨k,mk,_⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  obtain ⟨physical,U₀,b₀,o₀,_,bct,bi,bo,contains,back,owner,equiv,_⟩:=body k mk
  let B:=fun i:doubleEdgeOf R=>Classical.choice (real_mixed_corner_piece_exists R k mk i)
  let Oi:=fun i:doubleEdgeOf R=>U₀ ∩ ((Subtype.val:(B i).chartDomain→E) '' (B i).active)
  have oi(i:doubleEdgeOf R):IsOpen (Oi i):=o₀.inter ((B i).domainOpen.isOpenMap_subtype_val _ (B i).activeOpen)
  have cover:doubleEdgeOf R⊆⋃i,Oi i:=by
    intro x hx
    let i:doubleEdgeOf R:=⟨x,hx⟩
    exact mem_iUnion.mpr ⟨i,contains x hx,⟨(B i).origin,(B i).starts,(B i).atOrigin⟩⟩
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  have pc:Continuous (fun l:E=>l.val.point):=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have dc:IsClosed (doubleEdgeOf R):=(show IsClosed (H.HplusClosed∩H.HminusClosed) from isClosed_frontier.inter isClosed_frontier).preimage pc
  obtain ⟨F,finite⟩:=dc.isCompact.elim_finite_subcover Oi oi cover
  let O:Set E:=⋃i∈F,Oi i
  have Oo:IsOpen O:=isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>oi i))
  have O₀:O⊆U₀:=by
    intro a ha
    obtain ⟨i,_,hi⟩:=mem_iUnion₂.mp ha
    exact hi.1
  let U:Set E:=⋃s:ℝ,P s '' O
  have fc(s:ℝ):Continuous (P s):=ct.comp (continuous_const.prodMk continuous_id)
  have oU:IsOpen U:=isOpen_iUnion (fun s=>by
    have inv:P s '' O=(P (-s)) ⁻¹' O:=by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        change P (-s) (P s a)∈O
        rwa [←g,neg_add_cancel,z]
      · intro ha
        exact ⟨P (-s) x,ha,by rw [←g,add_neg_cancel,z]⟩
    rw [inv]
    exact Oo.preimage (fc (-s)))
  have pure:U⊆U₀:=by
    intro x hx
    obtain ⟨s,a,ha,rfl⟩:=mem_iUnion.mp hx
    exact (back s a).mpr (O₀ ha)
  have has:O⊆U:=fun x hx=>mem_iUnion.mpr ⟨0,x,hx,z x⟩
  have transU(t:ℝ)(x:E)(hx:x∈U):P t x∈U:=by
    obtain ⟨s,a,ha,rfl⟩:=mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨t+s,a,ha,g t s a⟩
  let inc:U→U₀:=Set.inclusion pure
  let b:=b₀∘inc
  have cm:Continuous inc:=continuous_subtype_val.subtype_mk _
  refine ⟨P,k,B,F,ct,z,g,mk,physical,O,U,b,Oo,oU,finite,has,rfl,oU.isClosed_compl.isCompact,?_,
    bct.comp cm,bi.comp (Set.inclusion_injective pure),bo.comp (oU.isOpenMap_inclusion pure),?_,?_,?_⟩
  · intro s x
    refine ⟨fun h=>?_,transU s x⟩
    have undo:=transU (-s) (P s x) h
    rwa [←g,neg_add_cancel,z] at undo
  · exact fun x o=>owner (inc x) o
  · exact fun x s r hr=>equiv (inc x) s (inc r) hr
  · intro x
    obtain ⟨s,a,ha,xa⟩:=mem_iUnion.mp x.property
    obtain ⟨i,hi,hiroom⟩:=mem_iUnion₂.mp ha
    obtain ⟨a',inA,readA⟩:=hiroom.2
    let v:U:=⟨a,has ha⟩
    have read:((B i).angle a').val=b v:=(owner (inc v) _).mp (by
      change H.OriginalSignedCutRayOrigin (k a).1 (k a).2 _
      rw [←readA]
      exact (B i).actual a' inA)
    refine ⟨i,hi,a',inA,readA.symm ▸ ha,s,?_,?_⟩
    · simpa only [readA] using xa
    · exact (equiv (inc v) s (inc x) xa.symm).trans (congrArg (H.originalDoubleKillingLabel s) read.symm)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_marked_degree_section_owns_a_finite_two_sided_corner_atlas_and_every_label_in_its_original_invariant_open_saturation_is_read_in_a_true_translated_material_room
