import C30RSeatEndsEveryMaterialPointFixedByTheCommonOriginalLabelPeriodHasStrictlyExpandingOutgoingAndReciprocallyContractingIncomingPhysicalNormalR3
import C30RSeatEndsActualReturnModels
open Set Function Filter Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- No assumption on the sign of the affine dilation or the location
of its possible fixed point. The reading uses the observed original phase
of S₁, the full original maximal affine domain and the original isometry. -/
def OriginalAdvancingPeriodRead (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(z:M×SpaceTimeModel)(T:ℝ):Prop:=
  let s:=orientedStationaryTime up T
  ∃e:ℝ×ℝ,0<e.1 ∧ 0<e.2 ∧ ActualAffineRead H z (H.stationaryPhase s z) e ∧
    (∀e',ActualAffineRead H z (H.stationaryPhase s z) e'→e'=e) ∧
    BijOn (readLift e) (H.originalCenteredAffineDomain z) (H.originalCenteredAffineDomain z) ∧
    (∀u∈H.originalCenteredAffineDomain z,H.originalCenteredAffinePhase z (readLift e u)=
      phaseScale e.2 (H.stationaryPhase s (H.originalCenteredAffinePhase z u))) ∧
    ActualReturnRayModels H z e T

private theorem material_orbit_self_pays_its_actual_ordinary_return_read
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
    (dyn:NativeMixedLabelDynamics R P k U b)(up:Bool)(y:edgeOf R.sectionSet)(T:ℝ)(tp:0<T)
    (ret:P T y=y)(pure:∀s,(P s y).val.point∈(if up then H.Hplus else H.Hminus)):
    OriginalAdvancingPeriodRead H up (k y).2 T:=by
  classical
  let E:=edgeOf R.sectionSet
  let f:=fun s:ℝ=>P s y
  let K:=range f
  have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
  have periodic:Function.Periodic f T:=by intro t;change P (t+T) y=P t y;rw [dyn.add,ret]
  have compact:IsCompact K:=by change IsCompact (range f);rw [←periodic.image_Icc tp 0];exact isCompact_Icc.image fc
  have ky:y∈K:=⟨0,dyn.zero y⟩
  have inv(t:ℝ)(z:K):P t z.val∈K:=by
    obtain ⟨s,h⟩:=z.property;exact ⟨t+s,(dyn.add t s y).trans (congrArg (P t) h)⟩
  have sign(z:E)(hz:z∈K):z.val.point∈(if up then H.Hplus else H.Hminus):=by obtain ⟨u,rfl⟩:=hz;exact pure u
  let FF:=fun (s:ℝ)(z:K)=>(⟨P s z.val,inv s z⟩:K)
  let Z:=fun z:K=>(k z.val).2
  let o:K:=⟨y,ky⟩
  obtain ⟨read,_,_,zero,grp,paid,base,A,positive,adv⟩:=
    the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance R P dyn.motion dyn.zero dyn.add k dyn.mark (fun s z=>(dyn.realizes s z (P s z)).mpr rfl) K compact inv up sign
  have hit:FF T o=o:=Subtype.ext ret
  let s:=orientedStationaryTime up T
  obtain ⟨drift,_,bij,phys,_⟩:=
    even_the_first_angular_return_strictly_advances_the_true_affine_generator_on_a_compact_invariant_ordinary_set H up Z FF read zero grp paid base A positive adv o T tp hit
  have past:P (-T) y=y:=by calc
    _=P (-T) (P T y):=by rw [ret]
    _=y:=by rw [←dyn.add,neg_add_cancel,dyn.zero]
  have back:FF (-s) o=o:=by
    apply Subtype.ext
    change P (-(orientedStationaryTime up T)) y=y
    cases up <;> simp only [orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> assumption
  have raw:=paid s o
  change ActualAffineRead H (Z o) (H.stationaryPhase s (Z (FF (-s) o))) (read s o) ∧
    (∀u,ActualAffineRead H (Z o) (H.stationaryPhase s (Z (FF (-s) o))) u→u=read s o) at raw
  rw [back] at raw
  exact ⟨read s o,drift,raw.1.2.1,raw.1,raw.2,bij,phys,
    a_genuine_advancing_return_on_an_original_maximal_affine_ray_produces_its_entire_translation_or_dilation_model_and_onto_physical_period_clock H (Z o) (read s o) raw.1.2.1 drift bij T tp⟩

/-- All of the selected missing positive labels, and separately all of the
selected missing negative labels, have a genuine open neighbourhood in the
SAME separated angular component on which the entire real label orbit
keeps its original single sign. On EVERY orbit in that neighbourhood the
SAME positive time supplies the advancing, unique, maximal AFFINE return.
In particular there is an open overlap with the material side on which to
compare the two physical readings. Nothing about the existence of the
missing affine origins in the ambient spacetime has been assumed. -/
theorem one_actual_common_period_on_the_mixed_component_pays_true_open_ordinary_neighbourhoods_of_both_missing_sign_sets_and_their_whole_material_affine_return_domains
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
    (uo:IsOpen U)(cover:doubleEdgeOf R⊆U)(inv:∀s y,P s y∈U↔y∈U)(dyn:NativeMixedLabelDynamics R P k U b)
    (c:edgeComponents R.sectionSet)(T:ℝ)(tp:0<T)(fix:∀y∈c.val,P T y=y):
    let E:=edgeOf R.sectionSet
    ∃(K V:Bool→Set E),(c.val\U)=K true∪K false ∧ Disjoint (K true) (K false) ∧
      (∀up,IsCompact (K up) ∧ K up⊆V up ∧ IsOpen (V up) ∧ V up⊆c.val ∧
        (∀s y,y∈V up→P s y∈V up) ∧ (∀y∈V up,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
        ∀y∈V up,OriginalAdvancingPeriodRead H up (k y).2 T) ∧ Disjoint (V true) (V false):=by
  classical
  intro E
  obtain ⟨i,ci⟩:=c.property
  obtain ⟨cc,_,_⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 i
  have oc:IsClopen c.val:=ci ▸ cc
  have pres(s:ℝ)(y:E)(h:y∈c.val):P s y∈c.val:=by
    let f:=fun t:ℝ=>P t y
    have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
    exact oc.connectedComponent_subset h ((isPreconnected_range fc).subset_connectedComponent ⟨0,dyn.zero y⟩ ⟨s,rfl⟩)
  obtain ⟨J,jmiss,dis,apart⟩:=the_true_closed_complement_of_an_original_open_bifurcation_atlas_splits_into_two_compact_invariant_ordinary_signs R P dyn.motion dyn.zero U uo (fun y hy=>cover hy) inv
  let K:=fun up:Bool=>(J up∩c.val)
  let O:=fun up:Bool=>ordinaryActualMarkRoom R up
  let V:=fun up:Bool=>{y:E|y∈c.val ∧ ∀t:ℝ,P t y∈O up}
  have op(up:Bool):IsOpen (O up):=(the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R up).1
  have ordinary(up:Bool)(y:E)(hy:y∈O up):y.val.point∈(if up then H.Hplus else H.Hminus):=
    (the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target R up).2.1 ⟨y,hy⟩
  have jo(up:Bool)(y:E)(hy:y∈J up):y∈O up:=by
    have outside:y∉U:=by
      change y∈Uᶜ
      rw [jmiss]
      cases up with
      | false=>exact Or.inr hy
      | true=>exact Or.inl hy
    have phys:=(apart up).2.2 y hy
    cases up with
    | false=>exact fun opp=>outside (cover (show y.val.point∈H.HplusClosed∩H.HminusClosed from ⟨opp,phys.1⟩))
    | true=>exact fun opp=>outside (cover (show y.val.point∈H.HplusClosed∩H.HminusClosed from ⟨phys.1,opp⟩))
  have inside(up:Bool):K up⊆V up:=fun y ⟨hy,cy⟩=>⟨cy,fun s=>jo up _ ((apart up).2.1 s y hy)⟩
  have vo(up:Bool):IsOpen (V up):=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let Strip:=Icc (0:ℝ) (0+T)
    let D: Set (ℝ×E):=(fun w:ℝ×E=>P w.1 w.2) ⁻¹' O up
    have all:Strip ×ˢ ({y}:Set E)⊆D:=by rintro ⟨t,z⟩ ⟨_,(rfl: z=y)⟩;exact hy.2 t
    obtain ⟨A,B,_,bo,sa,pt,box⟩:=generalized_tube_lemma (isCompact_Icc (a:=(0:ℝ)) (b:=0+T)) (isCompact_singleton (x:=y)) ((op up).preimage dyn.motion) all
    have yB:y∈B:=pt (mem_singleton _)
    filter_upwards [oc.isOpen.mem_nhds hy.1,bo.mem_nhds yB] with v cv vb
    refine ⟨cv,?_⟩
    intro t
    let f:=fun s:ℝ=>P s v
    have per:Periodic f T:=by intro s;change P (s+T) v=P s v;rw [dyn.add,fix v cv]
    have live: f t∈range f:=⟨t,rfl⟩
    rw [←per.image_Icc tp 0] at live
    obtain ⟨s,hs,equal⟩:=live
    have hsrc : f s∈O up := box (show (s,v)∈A ×ˢ B from ⟨sa hs,vb⟩)
    change f t∈O up
    rwa [←equal]
  have at0(up:Bool)(y:E)(hy:y∈V up):y∈O up:=(dyn.zero y) ▸ hy.2 0
  have split:(c.val\U)=K true∪K false:=by
    ext y
    change (y∈c.val ∧ y∉U)↔((y∈J true ∧ y∈c.val)∨(y∈J false ∧ y∈c.val))
    have m:y∉U↔y∈J true∨y∈J false:=by change y∈Uᶜ↔_;rw [jmiss];rfl
    constructor
    · rintro ⟨hc,hm⟩
      exact (m.mp hm).elim (fun h=>Or.inl ⟨h,hc⟩) (fun h=>Or.inr ⟨h,hc⟩)
    · rintro (⟨h,hc⟩|⟨h,hc⟩);exact ⟨hc,m.mpr (Or.inl h)⟩;exact ⟨hc,m.mpr (Or.inr h)⟩
  refine ⟨K,V,split,Disjoint.mono inter_subset_left inter_subset_left dis,?_,?_⟩
  · intro up
    refine ⟨(apart up).1.inter_right oc.isClosed,inside up,vo up,fun _ h=>h.1,?_,fun y hy=>ordinary up y (at0 up y hy),?_⟩
    · intro s y hy
      refine ⟨pres s y hy.1,?_⟩
      intro t;rw [←dyn.add];exact hy.2 _
    · intro y hy
      exact material_orbit_self_pays_its_actual_ordinary_return_read R dyn up y T tp (fix y hy.1) (fun s=>ordinary up _ (hy.2 s))
  · apply Set.disjoint_left.mpr
    intro y plus minus
    have x:=ordinary true y (at0 true y plus)
    have no:=at0 false y minus
    exact no x.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_common_period_on_the_mixed_component_pays_true_open_ordinary_neighbourhoods_of_both_missing_sign_sets_and_their_whole_material_affine_return_domains
