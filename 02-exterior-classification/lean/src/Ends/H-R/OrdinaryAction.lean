import C30RSeatEndsActualComponentCases
import C30RSeatEndsCornerTrace
import TOD6_OTHER_END_ACTUAL_C30R_EACH_TRUE_ORDINARY_COMPONENT_OF_THE_ACTUAL_SEPARATED_FINITE_EDGE_CARRIES_ITS_OWN_SMOOTH_ANGULAR_SURFACE_WHOSE_PHYSICAL_POINT_MAP_INTO_THE_ORIGINAL_SPACETIME_IS_SMOOTH
import TOD6_OTHER_END_ACTUAL_C30R_ACTUAL_CENTERED_TWO_ANGLE_ATLAS_USES_THE_NATIVE_ROOM_AT_ITS_OWN_CENTRE_AS_CHART_AT
import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_ORIGINAL_ORDINARY_COMPACT_LABELLED_EDGE_OWNS_ONE_ALL_TIME_GENERATOR_ACTION_FROM_ITS_ACTUAL_CENTERED_LOCAL_SCREEN_CHARTS_WITHOUT_ANY_EXTERNAL_ACTION_OR_COCYCLE_DATA_R8
import TOD6_OTHER_END_ACTUAL_C30R_ALL_REAL_STATIONARY_LABEL_TRANSLATIONS_ON_THE_ORIGINAL_COMPACT_ORDINARY_EDGE_ARE_JOINTLY_SMOOTH_IN_THE_PHYSICAL_CENTERED_ATLAS_R5
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Physical, centered generator coordinates and the real smooth all-time
stationary action on one actually occurring single-sign component. -/
def PhysicalOrdinaryComponentAction {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (c:edgeComponents R.sectionSet) (up:Bool) : Prop :=
  let C:=c.val
  let q:=fun l:C=>l.val.val.point
  let J:=if up then H else H.horizonTimeReverse
  ∃ (A:(i:C)→OriginalNormalizedSmoothNullLeafRoom J (q i))
    (e:C→OpenPartialHomeomorph C (ℝ×ℝ)) (B:ChartedSpace (ℝ×ℝ) C) (P:ℝ→C→C),
    letI : ChartedSpace (ℝ×ℝ) C := B
    let I:=𝓘(ℝ,ℝ×ℝ)
    IsManifold I ∞ C ∧ (∀i,chartAt (ℝ×ℝ) i=e i) ∧
      (∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x) ∧
      (∀i y,y∈(e i).target→ContMDiffAt I STModel ∞ (q∘(e i).symm) y) ∧
      (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧
      (∀s,ContMDiff I I ∞ (P s)) ∧ ContMDiff I STModel ∞ q ∧
      ∀i,∀ᶠ w:ℝ×C in 𝓝 ((0:ℝ),i),P w.1 w.2∈(e i).source ∧
        e i (P w.1 w.2)=((A i).read (J.flow.eval w.1 (q w.2))).2.1

theorem sign_pure_physical_component_has_smooth_all_time_generator_action
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) (up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    PhysicalOrdinaryComponentAction R c up := by
  classical
  let C:=c.val
  let J:=if up then H else H.horizonTimeReverse
  let q:=fun l:C=>l.val.val.point
  let _ : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,eq⟩:=c.property
  have all:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have oc:IsOpen C:=by change IsOpen c.val;rw [←eq];exact all.1.isOpen
  have compact:IsCompact C:=by change IsCompact c.val;rw [←eq];exact all.2.1
  let compactC : CompactSpace ↥C := isCompact_iff_compactSpace.mp compact
  let _ : CompactSpace ↥C := compactC
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ofJ (x:C) : q x∈J.Hplus := by
    have hp:=ord x.val x.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  obtain ⟨A,e,cent,src,base,once⟩ := H.the_actual_ordinary_R20_component_has_its_own_physical_centered_screens
    R.sectionSet R.closed R.connected R.nonempty R.mixed C oc up (fun x=>ord x.val x.property)
  let r:=fun i:C=>fun p:M=>((A i).read p).2.1
  have tgt:=the_native_writers_of_one_physical_label_surface_are_smooth_throughout_every_centered_screen_when_the_true_writers_are_smooth_at_their_own_centres_and_once_differentiable_on_their_own_full_targets
    q e r cent (fun i x h=>⟨(src i x h).1.symm,
      (show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,ℝ×ℝ) ∞
        (fun z:OriginalGeneratorTubeParameters=>z.2.1) ((A i).read (q x)) from
        contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ (src i x h).2⟩) base once
  have overlap_read (i j:C)(y:ℝ×ℝ)(hy:y∈((e i).symm.trans (e j)).source):
      ∃f:(ℝ×ℝ)→ℝ×ℝ,(fun u=>(e j) ((e i).symm u))=ᶠ[𝓝 y]f ∧ ContDiffAt ℝ ∞ f y := by
    have hi:y∈(e i).target:=hy.1
    have hj:(e i).symm y∈(e j).source:=hy.2
    let Q:=q∘(e i).symm
    let f:=fun v:ℝ×ℝ=>((A j).read (Q v)).2.1
    have ct:ContinuousAt (e i).symm y:=(e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hi)
    have around:∀ᶠ z in 𝓝 y,(e i).symm z∈(e j).source:=ct.preimage_mem_nhds ((e j).open_source.mem_nhds hj)
    have ss:ContDiffAt ℝ ∞ (((A j).read)∘Q) y:=contMDiffAt_iff_contDiffAt.mp ((src j _ hj).2.comp y (tgt i _ hi))
    exact ⟨f,around.mono (fun z h=>(src j _ h).1.symm),ss.snd.fst⟩
  obtain ⟨B,man,_,chart⟩:=the_actual_centered_angle_atlas_can_install_exactly_its_own_native_chart_at_each_original_label e cent overlap_read
  obtain ⟨P,zero,law,inv,loc⟩:=J.a_true_compact_ordinary_edge_with_its_actual_centered_finite_face_charts_pays_one_global_all_real_generator_action_and_the_exact_original_stationary_screen_reads_with_no_assumed_quotient_action_compatibility
    q qc ofJ A e cent (fun i x h=>(src i x h).1)
  letI nativeChart : ChartedSpace (ℝ×ℝ) ↥C := B
  letI nativeManifold : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C := man
  obtain ⟨joint,times,phys⟩:=@ClassificationInput.the_genuine_original_stationary_generator_label_action_on_the_true_compact_edge_is_jointly_smooth_for_every_real_time_by_its_actual_physical_centered_room
    M S _ _ _ _ _ _ J ↥C _ B man compactC q A e (fun i=>(chart i).2) tgt P zero law loc
  exact ⟨A,e,B,P,man,fun i=>(chart i).2,fun i x h=>(src i x h).1,tgt,zero,law,inv,joint,times,phys,loc⟩

/-- An actual finite component, not a guessed list of end types: if no
registered physical double label occurs then all its generators carry
one smooth all-real action in one physical ordinary atlas. -/
theorem all_physical_edge_components_have_actual_corner_trace_or_an_original_ordinary_action
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) :
    (∃ l∈c.val,∃ A:H.ActualDoubleAxisMark l.val,
        A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side) ∨
    ∃up:Bool,PhysicalOrdinaryComponentAction R c up := by
  rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with h|⟨up,ord⟩
  · obtain ⟨l,lc,db⟩:=h
    obtain ⟨A,pay⟩:=original_corner_label_on_the_same_end_has_real_geometric_and_flux_traces R l db
    exact Or.inl ⟨l,lc,A,pay⟩
  · exact Or.inr ⟨up,sign_pure_physical_component_has_smooth_all_time_generator_action R c up ord⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_physical_edge_components_have_actual_corner_trace_or_an_original_ordinary_action
