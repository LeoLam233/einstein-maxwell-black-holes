import C30RSeatEndsOrdinaryAction
import TOD6_OTHER_END_ACTUAL_THE_REVERSE_STATIONARY_MOTION_OF_EVERY_ACTUAL_FINITE_ONE_SHEET_LABEL_PATH_FOLLOWS_A_SINGLE_CHAIN_OF_TRUE_NONNULL_GENERATOR_ARCS_WITHOUT_AN_INVARIANT_EDGE_SECTION_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_REAL_COMPACT_ORDINARY_FUTURE_FINITE_EDGE_PAYS_ONE_UNIFORM_STRICT_AFFINE_ORDER_GAP_FOR_ALL_TRUE_STATIONARY_TRANSLATIONS_ON_THEIR_ACTUAL_MAXIMAL_RAYS_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORDINARY_PAST_FINITE_SECTION_USES_ITS_ORIGINAL_ACAUSAL_COPY_AND_PHYSICAL_METRIC_TO_EXCLUDE_BOTH_SIGNED_PROJECTIVE_AFFINE_RETURNS_WITHOUT_A_NEW_SECTION_OR_A_REVERSED_AFFINE_CLOCK_R6
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- True generator incidence over arbitrarily large positive or negative
stationary times, and the strict affine ordering of any sufficiently
separated pair of section translates, on the same entire R20 component. -/
theorem actual_ordinary_component_all_times_follow_one_true_generator_chain_and_have_uniform_affine_order
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    let C:=c.val
    let J:=if up then H else H.horizonTimeReverse
    let q:=fun l:C=>l.val.val.point
    (∃P:ℝ→C→C,Continuous (fun w:ℝ×C=>P w.1 w.2) ∧
      (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      ∀x (s t:ℝ),OriginalTrueOrdinaryGeneratorChain J
        (J.flow.eval (-s) (q (P s x))) (J.flow.eval (-t) (q (P t x)))) ∧
    ∃A>0,∀a b:ℝ,A≤b-a→∀x y:C,∀z:M×SpaceTimeModel,
      J.flightEnergy z=0→J.flightDirection z<0→
      ∀u∈J.originalCenteredAffineDomain z,∀v∈J.originalCenteredAffineDomain z,
        (J.originalCenteredAffinePhase z u).1=J.flow.eval a (q x)→
        (J.originalCenteredAffinePhase z v).1=J.flow.eval b (q y)→u<v := by
  classical
  intro C J q
  obtain ⟨A,e,B,P,man,chart,reads,tgt,zero,law,inv,joint,times,phys,loc⟩:=
    sign_pure_physical_component_has_smooth_all_time_generator_action R c up ord
  have jc : Continuous (fun w:ℝ×C=>P w.1 w.2):=joint.continuous
  have qc : Continuous q := OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ofJ (x:C) : q x∈J.Hplus := by
    have hp:=ord x.val x.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  constructor
  · refine ⟨P,jc,zero,law,?_⟩
    intro x
    let f:=fun t:ℝ=>q (P t x)
    have cf : Continuous f := qc.comp (jc.comp (continuous_id.prodMk continuous_const))
    apply J.every_one_sheet_path_reading_the_actual_projected_stationary_motion_locally_has_its_backward_shifted_section_events_all_on_the_same_finite_chain_of_true_null_generators f id cf continuous_id (fun t=>(ofJ (P t x)).1)
    intro t
    let y:=P t x
    refine ⟨(A y).toOriginalActualOrdinaryNullLeafRoom,?_⟩
    have ct : Continuous (fun v:ℝ=>(v-t,y)) := (continuous_id.sub continuous_const).prodMk continuous_const
    have move : Tendsto (fun v:ℝ=>(v-t,y)) (𝓝 t) (𝓝 (0,y)) := by simpa using ct.tendsto t
    have ld := move.eventually (loc y)
    filter_upwards [ld] with v h
    change P (v-t) y∈(e y).source ∧ e y (P (v-t) y)=((A y).read (J.flow.eval (v-t) (q y))).2.1 at h
    have eq:P (v-t) y=P v x:=by change P (v-t) (P t x)=_; rw [←law,sub_add_cancel]
    rw [eq] at h
    exact (reads y (P v x) h.1).trans h.2
  · obtain ⟨base,m⟩:=c.property
    have edgeFacts:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 base
    have compact : IsCompact C:=by change IsCompact c.val;rw [←m];exact edgeFacts.2.1
    let _ : CompactSpace C:=isCompact_iff_compactSpace.mp compact
    have compactImage:IsCompact (range q):=isCompact_range qc
    have closureH(x:C):q x∈closure ((Subtype.val:H.outside→M) '' R.sectionSet):=
      H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val.val x.val.property.1
    have copy: ∃Q:Set J.outside,Subtype.val '' Q=(Subtype.val:H.outside→M) '' R.sectionSet ∧
        ∀a b:J.outside,a∈Q→b∈Q→CausalIn J.g J.timeDirection J.outside a b→a=b:=by
      cases up
      · exact reversing_the_time_direction_on_the_very_same_exterior_preserves_acausality_of_the_same_section_with_exactly_the_same_ambient_image H.g H.timeDirection H.outside H.horizonTimeReverse.outside H.horizonTimeReverse_outside R.sectionSet R.acausal
      · exact ⟨R.sectionSet,rfl,R.acausal⟩
    obtain ⟨Q,same,ac⟩:=copy
    obtain ⟨o,mem⟩:=R.nonempty
    have notempty : ((Subtype.val:J.outside→M) '' Q).Nonempty := same.symm ▸ ⟨o.val,o,mem,rfl⟩
    obtain ⟨_,p,hp,_⟩:=notempty
    have inH : range q ⊆ J.Hplus:=by rintro _ ⟨x,rfl⟩;exact ofJ x
    have near:range q⊆closure ((Subtype.val:J.outside→M) '' Q):=by rw [same];rintro _ ⟨x,rfl⟩;exact closureH x
    obtain ⟨a,ap,read⟩:=J.one_compact_original_ordinary_finite_edge_pays_the_same_uniform_strict_order_gap_for_every_reading_on_every_genuine_future_affine_generator_without_assuming_an_order_bound Q ac p hp (range q) compactImage inH near
    exact ⟨a,ap,fun s t st x y=>read s t st (q x) ⟨x,rfl⟩ (q y) ⟨y,rfl⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_ordinary_component_all_times_follow_one_true_generator_chain_and_have_uniform_affine_order
