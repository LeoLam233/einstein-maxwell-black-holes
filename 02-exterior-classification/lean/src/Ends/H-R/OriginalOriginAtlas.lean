import C30RSeatEndsOpenOriginCore
open Set Function Topology Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private def continuousTimeHomeomorph {X:Type*}[TopologicalSpace X](P:ℝ→X→X)
    (jp:Continuous (fun w:ℝ×X=>P w.1 w.2))(zero:∀x,P 0 x=x)
    (add:∀s t x,P (s+t) x=P s (P t x))(s:ℝ):X≃ₜX where
  toFun:=P s
  invFun:=P (-s)
  left_inv:=fun x=>by rw [←add,neg_add_cancel,zero]
  right_inv:=fun x=>by rw [←add,add_neg_cancel,zero]
  continuous_toFun:=jp.comp (continuous_const.prodMk continuous_id)
  continuous_invFun:=jp.comp (continuous_const.prodMk continuous_id)

theorem the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    ∀l∈edgeOf R.sectionSet,l.point∈H.HplusClosed∪H.HminusClosed:=by
  let past:=chronoPast H.g H.timeDirection H.saturatedEnd
  let future:=chronoFuture H.g H.timeDirection H.saturatedEnd
  intro l hl
  have cp:=closure_mono (show H.outside⊆past from fun _ h=>h.1) (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  have cf:=closure_mono (show H.outside⊆future from fun _ h=>h.2) (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  by_cases hp:l.point∈past
  · exact Or.inr ⟨cf,fun h=>hl.2 ⟨hp,interior_subset h⟩⟩
  · exact Or.inl ⟨cp,fun h=>hp (interior_subset h)⟩

/-- The genuine (not adjoined) bifurcation region is an actual invariant OPEN
subset of all physical angular labels. It is openly and injectively embedded in
the real separated double surface, with its original horizon-side germ and its
UNIQUE whole physical Killing-orbit correspondence. Every doubled edge point,
including each of its mixed angular chart neighborhoods, lies there. The closed
complement is compact and purely ordinary, not asserted empty. -/
theorem the_whole_R20_edge_has_a_true_equivariant_open_bifurcation_atlas_and_only_ordinary_angles_in_its_compact_complement
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet
    let D:=H.originalPhysicalSeparatedDoubleSurface
    ∃P:ℝ→E→E,Continuous (fun a:ℝ×E=>P a.1 a.2) ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      ∀k:E→Bool×(M×SpaceTimeModel),H.IntrinsicMixedFiniteSectionMark E k→
      (∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k (P s x))) ∧
      ∃(U:Set E)(b:U→D),IsOpen U ∧ IsCompact (Uᶜ:Set E) ∧ Continuous b ∧ Injective b ∧ IsOpenMap b ∧
        (∀x:E,x.val.point∈H.HplusClosed∩H.HminusClosed→x∈U) ∧
        (∀s x,P s x∈U↔x∈U) ∧
        (∀x:U,∀o:D,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val ↔ o=b x) ∧
        (∀x:U,∀s,∀v:U,v.val=P s x.val→b v=H.originalDoubleKillingLabel s (b x)) ∧
        ∀x:U,x.val.val.point∈H.HplusClosed∩H.HminusClosed→(b x).val=x.val.val :=by
  classical
  intro E D
  obtain ⟨P,ct,z,g,iv,exactP⟩:=the_full_R20_edge_has_an_intrinsic_all_time_action_and_exactly_one_physical_angular_recipient_across_any_number_of_axis_changes R
  refine ⟨P,ct,z,g,?_⟩
  intro k mk
  refine ⟨fun s x=>((exactP k k mk mk s x).1 (P s x)).mpr rfl,?_⟩
  let inc:=fun (x:E)(o:D)=>H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o.val
  let U:=openIncidenceRegion inc
  have funY {x:E}{o p:D}(a:inc x o)(b:inc x p):o=p:=Subtype.ext
    (H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time.1 _ _ _ _ a b)
  have funX {x y:E}{o:D}(a:inc x o)(b:inc y o):x=y:=
    every_signed_maximal_generator_class_hits_the_full_R20_finite_edge_in_at_most_one_genuine_separated_label R mk mk x y
     ((H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.1 _ _).mpr (Or.inr ⟨o.val,a,b⟩))
  obtain ⟨b,bc,bi,bo,bp,read⟩:=the_real_open_part_of_a_partial_one_to_one_incidence_is_an_open_embedding inc (@funY) (@funX)
  have uo:IsOpen U:=open_incidence_region_is_open inc
  let _ :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  have push(s:ℝ)(x:E)(o:D):inc x o→inc (P s x) (H.originalDoubleKillingLabel s o):=(exactP k k mk mk s x).2 o.val
  obtain ⟨dt,dz,dg,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have invariant(s:ℝ)(x:E)(hx:x∈U):P s x∈U:=
    actual_homeomorphisms_carry_a_native_open_incidence_room_to_a_native_open_incidence_room inc (continuousTimeHomeomorph P ct z g s)
      (continuousTimeHomeomorph H.originalDoubleKillingLabel dt dz (fun u v q=>dg v u q) s) (push s) x hx
  refine ⟨U,b,uo,uo.isClosed_compl.isCompact,bc,bi,bo,?_,?_,read,?_,?_⟩
  · intro x db
    obtain ⟨O,V,oo,vo,j,x₀,xc,_,T,to_,memT,hit,_⟩:=H.the_actual_R20_corner_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow R (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) k mk x db
    let a:=fun t:T=>t.val.val
    let d:=fun t:T=>(j t.val).val
    have ae:IsOpenEmbedding a:=oo.isOpenEmbedding_subtypeVal.comp to_.isOpenEmbedding_subtypeVal
    have de:IsOpenEmbedding d:=vo.isOpenEmbedding_subtypeVal.comp (j.isOpenEmbedding.comp to_.isOpenEmbedding_subtypeVal)
    exact ⟨O,T,a,d,ae,de,⟨⟨x₀,memT⟩,Subtype.ext xc⟩,fun t=>hit t.val t.property⟩
  · intro s x
    exact ⟨fun h=>(iv s x).1 ▸ invariant (-s) (P s x) h,invariant s x⟩
  · intro x s v e
    exact (funY (bp v) (e.symm ▸ push s x.val (b x) (bp x)))
  · intro x db
    obtain ⟨A,atA⟩:=(mk x.val).2.2.1 db
    have real:inc x.val (⟨x.val.val,db⟩:D):=by
      change H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 x.val.val
      rw [(mk x.val).2.1.mpr db.1,atA]
      exact ⟨db,A,H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
    exact congrArg Subtype.val (funY (bp x) real)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_R20_edge_has_a_true_equivariant_open_bifurcation_atlas_and_only_ordinary_angles_in_its_compact_complement
