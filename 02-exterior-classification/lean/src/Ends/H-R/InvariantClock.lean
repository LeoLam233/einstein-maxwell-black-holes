import C30RSeatEndsEveryMarkNonreturn
import C30RSeatEndsOrdinaryGenerators
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem original_open_future(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem sign_nondouble {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ original_open_future H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=original_open_future H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩

private theorem compact_sign_uniform_affine_order
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (C:Set (edgeOf R.sectionSet))(compact:IsCompact C)(up:Bool)
    (ord:∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    let q:=fun l:C=>l.val.val.point
    let J:=if up then H else H.horizonTimeReverse
    ∃A>0,∀a b:ℝ,A≤b-a→∀x y:C,∀z:M×SpaceTimeModel,
      J.flightEnergy z=0→J.flightDirection z<0→
      ∀u∈J.originalCenteredAffineDomain z,∀v∈J.originalCenteredAffineDomain z,
        (J.originalCenteredAffinePhase z u).1=J.flow.eval a (q x)→
        (J.originalCenteredAffinePhase z v).1=J.flow.eval b (q y)→u<v :=by
  intro q J
  have qc : Continuous q := OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ofJ (x:C) : q x∈J.Hplus := by
    have hp:=ord x.val x.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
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

/-- The same mixed R20 Killing action also gives actual affine positions and speeds on the compact remaining signs, even inside a connected component containing both types of true angles. -/
theorem the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (flow:Continuous (fun w:ℝ×edgeOf R.sectionSet=>F w.1 w.2))(zF:∀x,F 0 x=x)(gF:∀s t x,F (s+t) x=F s (F t x))
    (v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (routes:∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((v x).1,H.stationaryPhase s (v x).2) (v (F s x)))
    (C:Set (edgeOf R.sectionSet))(compact:IsCompact C)(fixed:∀s (x:C),F s x.val∈C)
    (up:Bool)(ord:∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let q:=fun y:C=>y.val.val.point
    let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,fixed s x⟩:C)
    let k:=fun x:C=>(v x.val).2
    ∃reading:ℝ→C→ℝ×ℝ,
      (∀y,(k y).1=q y ∧ (k y).2≠0 ∧ (if up then H else H.horizonTimeReverse).trueOrientedOrdinaryHorizonVelocity (q y) (k y).2) ∧
      Continuous (fun x:ℝ×C=>P x.1 x.2) ∧
      (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s y,let z:=H.stationaryPhase s (k (P (-s) y))
        ActualAffineRead H (k y) z (reading s y) ∧ (∀e,ActualAffineRead H (k y) z e→e=reading s y)) ∧
      (∀y,reading 0 y=(0,1)) ∧ ∃A>0,∀s t:ℝ,A≤(if up then t-s else s-t)→∀y:C,(reading s y).1<(reading t y).1 := by
  classical
  intro q P k
  have get(s:ℝ)(x:edgeOf R.sectionSet)(same:(v x).1=(v (F s x)).1)(nd:(F s x).val.point∉H.HplusClosed∩H.HminusClosed):
      let z:=H.stationaryPhase s (v x).2;let w:=(v (F s x)).2
      ∃e:ℝ×ℝ,ActualAffineRead H z w e ∧ ActualAffineRead H w z (reverseRead e) ∧ (∀r,ActualAffineRead H z w r→ r=e) ∧ (∀r,ActualAffineRead H w z r→ r=reverseRead e):=by
    intro a w
    have rel:=(H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.2.1 ((v x).1,H.stationaryPhase s (v x).2) (v (F s x)) same).mp (routes s x)
    obtain ⟨nz,no⟩:=every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mv (F s x) nd
    apply true_unique_read_in_both_directions H a w nz _ rel
    intro t ti tp eq
    apply no t ti tp
    rw [eq,(mv (F s x)).1]
    exact H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet _ (F s x).property.1
  have z(s:ℝ)(y:C):F s (P (-s) y).val=y.val:=by change F s (F (-s) y.val)=y.val;rw [←gF,add_neg_cancel,zF]
  have wt(y:C): (v y.val).1=up ∧ y.val.val.point∉H.HplusClosed∩H.HminusClosed:=
    sign_nondouble R mv y.val up (ord y.val y.property)
  have all(s:ℝ)(y:C):let w:=H.stationaryPhase s (k (P (-s) y)); ∃! e:ℝ×ℝ,ActualAffineRead H (k y) w e:=by
    intro w
    have same:(v (P (-s) y).val).1=(v (F s (P (-s) y).val)).1:=by rw [z,(wt (P (-s) y)).1,(wt y).1]
    have nd:(F s (P (-s) y).val).val.point∉H.HplusClosed∩H.HminusClosed:=z s y ▸ (wt y).2
    obtain ⟨a,_,rev,_,only⟩:=get s (P (-s) y).val same nd
    rw [z] at rev only
    exact ⟨reverseRead a,rev,only⟩
  let rr:=fun s y=>(all s y).choose
  have read(s:ℝ)(y:C):ActualAffineRead H (k y) (H.stationaryPhase s (k (P (-s) y))) (rr s y):=(all s y).choose_spec.1
  have only(s:ℝ)(y:C)(e)(ok:ActualAffineRead H (k y) (H.stationaryPhase s (k (P (-s) y))) e):e=rr s y:=(all s y).choose_spec.2 e ok
  have zero(y:C):P 0 y=y:=Subtype.ext (zF _)
  have idk(y:C):(k y).1=q y:=(mv y.val).1
  let J:=if up then H else H.horizonTimeReverse
  have gen(y:C): J.trueOrientedOrdinaryHorizonVelocity (q y) (k y).2:=by
    have h:=(mv y.val).2.2.2 (wt y).2
    rw [(wt y).1] at h
    exact h.2.1
  have jc:Continuous (fun x:ℝ×C=>P x.1 x.2):=
    (flow.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine ⟨rr,fun y=>⟨idk y,(every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mv y.val (wt y).2).1,gen y⟩,
    jc,zero,fun s t x=>Subtype.ext (gF s t x.val),fun s y=>⟨read s y,only s y⟩,?_,?_⟩
  · intro y
    apply (only 0 y (0,1) ?_).symm
    obtain ⟨a,b⟩:=true_zero_read H (k y)
    have shift:H.stationaryPhase 0 (k y)=k y:=(H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity).2.2 (k y)
    rw [neg_zero,zero,shift]
    exact ⟨a,zero_lt_one,b.trans (Prod.ext rfl (one_smul ℝ (k y).2).symm)⟩
  · obtain ⟨A,ap,strict⟩:=compact_sign_uniform_affine_order R C compact up ord
    refine ⟨A,ap,?_⟩
    intro s t gap y
    have orient:J.flightEnergy (k y)=0 ∧ J.flightDirection (k y)<0:=by
      have aux(m:M)(e:m=q y):J.g m ((k y).2:SpaceTimeModel) (k y).2=0 ∧ J.g m ((k y).2:SpaceTimeModel) (J.timeDirection m)<0:=by
        subst m;exact ⟨(gen y).1,(gen y).2.1⟩
      exact aux (k y).1 (idk y)
    have common:J.originalCenteredAffineDomain (k y)=H.originalCenteredAffineDomain (k y) ∧
        EqOn (J.originalCenteredAffinePhase (k y)) (H.originalCenteredAffinePhase (k y)) (H.originalCenteredAffineDomain (k y)):=by
      cases up
      · exact H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch (k y)
      · exact ⟨rfl,fun _ _=>rfl⟩
    let time:=fun a:ℝ=>if up then a else -a
    have proj(a:ℝ):(J.originalCenteredAffinePhase (k y) (rr a y).1).1=J.flow.eval (time a) (q (P (-a) y)):=by
      rw [common.2 (read a y).1,(read a y).2.2]
      change H.flow.eval a (k (P (-a) y)).1=J.flow.eval (time a) (q (P (-a) y))
      rw [idk]
      cases up
      · change H.flow.eval a _=H.flow.eval (- -a) _;rw [neg_neg]
      · rfl
    have sg:A≤time t-time s:=by cases up <;> simp [time] at gap ⊢ <;> linarith
    exact strict (time s) (time t) sg (P (-s) y) (P (-t) y) (k y) orient.1 orient.2 _ (common.1.symm ▸ (read s y).1) _ (common.1.symm ▸ (read t y).1) (proj s) (proj t)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance
