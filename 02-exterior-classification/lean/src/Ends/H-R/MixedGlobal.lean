import C30RSeatEndsOriginalSignedMarks
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_SMOOTHED_ORIGINAL_FINITE_SECTION_CHART_PAYS_THE_TWO_SIGNED_ORDINARY_GENERATOR_EXCLUSIONS_IN_ITS_OWN_ACAUSAL_SECTION_CLOSURE_WITHOUT_A_RAY_OR_AN_EXTRA_DEFINING_FUNCTION_R2

import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_LOCAL_ORDINARY_SCREEN_AND_SEPARATED_CORNER_PATCH_MOTIONS_EXTEND_TO_OPEN_NEIGHBORHOODS_OF_THE_SAME_MIXED_SECTION_WITH_THEIR_PHYSICAL_RELATION_UNCHANGED_R3

import C30RSeatEndsMixedOrdinary

import C30RSeatEndsMixedCorner

import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_COMPACT_MIXED_FINITE_EDGE_GLOBALIZES_ITS_LOCAL_STATIONARY_PHASE_READS_WITHOUT_ANY_PRESUPPOSED_LABEL_ACTION_OR_COCYCLE_R3

import Mathlib.Topology.Compactness.Compact

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A genuine germ of joint continuity near every (0,x) yields a uniform short strip
by compactness. Group translation then propagates it to every real time. -/
private theorem continuous_group_from_the_real_compact_strip {X:Type*}[TopologicalSpace X][CompactSpace X]
    (P:ℝ→X→X)(group:∀s t x,P (s+t) x=P s (P t x))
    (germ:∀x:X,∀ᶠ a:ℝ×X in 𝓝 (0,x),ContinuousAt (fun z:ℝ×X=>P z.1 z.2) a):
    Continuous (fun z:ℝ×X=>P z.1 z.2):=by
  let A:=fun z:ℝ×X=>P z.1 z.2
  let good:Set (ℝ×X):={a|ContinuousAt A a}
  have basis:({0}:Set ℝ)×ˢ (univ:Set X)⊆interior good:=by
    rintro ⟨t,x⟩ ⟨hz,_⟩
    have h:t=0:=hz
    subst t;exact mem_interior_iff_mem_nhds.mpr (germ x)
  obtain ⟨I,V,iO,_,contains,full,strip⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=X)) isOpen_interior basis
  have io:(0:ℝ)∈I:=contains (mem_singleton 0)
  have small(t:ℝ)(ht:t∈I):Continuous (P t):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    have atx:ContinuousAt A (t,x):=interior_subset (strip ⟨ht,full (mem_univ x)⟩)
    exact atx.comp (f:=fun z:X=>(t,z)) (g:=A) (continuous_const.prodMk continuous_id).continuousAt
  let V₀:Set ℝ:={t|Continuous (P t)}
  have step(s:ℝ):∀ᶠ w:ℝ in 𝓝 s,w∈V₀↔s∈V₀:=by
    have c:Tendsto (fun w:ℝ=>w-s) (𝓝 s) (𝓝 0):=by
      have v:Continuous (fun w:ℝ=>w-s):=continuous_id.sub continuous_const
      simpa only [sub_self] using v.tendsto s
    have d:Tendsto (fun w:ℝ=>s-w) (𝓝 s) (𝓝 0):=by
      have v:Continuous (fun w:ℝ=>s-w):=continuous_const.sub continuous_id
      simpa only [sub_self] using v.tendsto s
    filter_upwards [c.eventually (iO.mem_nhds io),d.eventually (iO.mem_nhds io)] with w wc wd
    constructor
    · intro ww
      have e:P s=P (s-w)∘P w:=funext (fun x=>(congrArg (fun t:ℝ=>P t x) (sub_add_cancel s w).symm).trans (group (s-w) w x))
      change Continuous (P s);rw [e];exact (small _ wd).comp ww
    · intro ss
      have e:P w=P (w-s)∘P s:=funext (fun x=>(congrArg (fun t:ℝ=>P t x) (sub_add_cancel w s).symm).trans (group (w-s) s x))
      change Continuous (P w);rw [e];exact (small _ wc).comp ss
  have op:IsOpen V₀:=isOpen_iff_mem_nhds.mpr (fun s hs=>(step s).mono fun _ h=>h.mpr hs)
  have no:IsOpen V₀ᶜ:=isOpen_iff_mem_nhds.mpr (fun s hs=>(step s).mono fun _ h w=>hs (h.mp w))
  have entire:V₀=univ:=(show IsClopen V₀ from ⟨isOpen_compl_iff.mp no,op⟩).eq_univ ⟨0,small 0 io⟩
  have all(t:ℝ):Continuous (P t):=by change t∈V₀; rw [entire]; exact mem_univ t
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  let shift:=fun z:ℝ×X=>(z.1-s,P s z.2)
  have sc:Continuous shift:=(continuous_fst.sub continuous_const).prodMk ((all s).comp continuous_snd)
  have at0:shift (s,x)=(0,P s x):=Prod.ext (sub_self s) rfl
  have cv:ContinuousAt A (shift (s,x)):=by rw [at0]; exact (germ (P s x)).self_of_nhds
  have eq:A=A∘shift:=funext fun z=>(congrArg (fun t:ℝ=>P t z.2) (sub_add_cancel z.1 s).symm).trans (group (z.1-s) s z.2)
  have joint:ContinuousAt (A∘shift) (s,x):=cv.comp (f:=shift) (g:=A) sc.continuousAt
  change ContinuousAt A (s,x)
  exact (congrArg (fun f=>ContinuousAt f (s,x)) eq).mpr joint

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

/-- No pre-existing flow opN the labels, no continuous choice of ray velocities, no equality
of the two null phases, and no compact-axis origin opN the ordinary part is required. -/
theorem the_whole_actual_R20_mixed_edge_has_one_jointly_continuous_all_time_stationary_action_and_exact_original_ray_origins
    [T2Space M][SecondCountableTopology M]
    (H:ClassificationInput (M:=M) (S:=S)) (S₁:OriginalC30RSignedDegreeSection H):
    let core:=S₁.sectionSet;let C:=C30RSeatEnds.edgeOf S₁.sectionSet
    ∃(k:C→Bool×(M×SpaceTimeModel))(P:ℝ→C→C),H.IntrinsicMixedFiniteSectionMark C k ∧
      Continuous (fun a:ℝ×C=>P a.1 a.2) ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      (∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
        ((k x).1,H.stationaryPhase s (k x).2) (k (P s x))) ∧
      (∀s x,(k x).1=(k (P s x)).1→H.originalSameOrientedAffineGenerator (H.stationaryPhase s (k x).2) (k (P s x)).2) ∧
      ∀s x o,H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o→
        H.OriginalSignedCutRayOrigin (k (P s x)).1 (k (P s x)).2 (H.actualSeparatedStationaryHomeomorph s o):=by
  classical
  intro core C
  have compact:IsCompact C:=S₁.mixed.1
  let :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  have hull:∀l∈C,l.point∈closure (Subtype.val '' core):=by
    intro l hl
    apply (closure_minimal (s:=actualS1OriginalInteriorLabels H core) (t:=OriginalExteriorSideGerm.point ⁻¹' closure (Subtype.val '' core)) ?_ (isClosed_closure.preimage OriginalExteriorSideGerm.point_continuous)) hl.1
    intro x hx
    exact subset_closure hx
  let past:=chronoPast H.g H.timeDirection H.saturatedEnd
  let future:=chronoFuture H.g H.timeDirection H.saturatedEnd
  have edge:∀l∈C,l.point∈H.HplusClosed∪H.HminusClosed:=by
    intro l hl
    have cp:=closure_mono (show H.outside⊆past from fun _ h=>h.1) (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
    have cf:=closure_mono (show H.outside⊆future from fun _ h=>h.2) (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
    by_cases hp:l.point∈past
    · exact Or.inr ⟨cf,fun h=>hl.2 ⟨hp,interior_subset h⟩⟩
    · exact Or.inl ⟨cp,fun h=>hp (interior_subset h)⟩
  obtain ⟨k,mk,allmark⟩:=C30RSeatEnds.the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet S₁
  let pt:=fun x:C=>x.val.point
  have pc:Continuous pt:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  let db:Set C:=pt ⁻¹' (H.HplusClosed∩H.HminusClosed)
  have dbcl:IsClosed db:=(show IsClosed (H.HplusClosed∩H.HminusClosed) from isClosed_frontier.inter isClosed_frontier).preimage pc
  let R:=fun (s:ℝ)(x y:C)=>Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k y)
  let geom:=fun O:Set C=> ((∃b,∀x∈O,(k x).1=b) ∧ InjOn pt O ∧
      ∀x∈O,∀t∈H.originalCenteredAffineDomain (k x).2,0<t→∀y∈O,(H.originalCenteredAffinePhase (k x).2 t).1≠y.val.point) ∨
      (∃origin:O→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),Injective origin ∧
       ∀x:O,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 (origin x))
  obtain ⟨_,signed,_,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  have charts(u:C):∃(W:Set C)(F:ℝ×C→C),IsOpen W ∧ u∈W ∧ geom W ∧
      ∀x∈W,F (0,x)=x ∧ (∀ᶠ a:ℝ×C in 𝓝 (0,x),ContinuousAt F a) ∧ (∀ᶠ a:ℝ×C in 𝓝 (0,x),R a.1 a.2 (F a)):=by
    by_cases orig:u∈db
    · obtain ⟨U,V,op,_,j,u₀,cu,_,T,ot,tu,origin,Ωopen,allZero,P,cP,_,zP,act⟩:=
        H.the_actual_R20_corner_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow S₁ edge k mk u orig
      let Ω:Set (ℝ×U):={a|H.originalDoubleKillingLabel a.1 (j a.2).val∈V}
      obtain ⟨W,wOpen,w0,J,F,read,go⟩:=
        actual_local_motion_of_the_separated_double_foot_chart_has_a_total_representative_on_the_same_open_set_of_true_section_labels U op u₀ T ot tu Ω Ωopen allZero P cP zP R act
      have inj:Injective (fun x:W=>(j (J x)).val.val):=by
        intro x y eq
        have same:j (J x)=j (J y):=Subtype.ext (Subtype.ext eq)
        exact Subtype.ext ((read x).1.symm.trans ((congrArg Subtype.val (j.injective same)).trans (read y).1))
      refine ⟨W,F,wOpen,(show u₀.val=u from Subtype.ext cu) ▸ w0,Or.inr ⟨_,inj,?_⟩,go⟩
      intro x
      have hx:=origin _ (read x).2
      simpa only [(read x).1] using hx
    · let b:=(k u).1
      have ord:u.val.point∈(if b then H.Hplus else H.Hminus):=by
        have raw:=(mk u).2.2.2 orig
        cases h:b
        · have sign:(k u).1=false:=h
          rw [sign] at raw
          have q:u.val.point∈H.horizonTimeReverse.HplusClosed ∧ u.val.point∈chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection H.horizonTimeReverse.saturatedEnd:=raw.1
          rw [H.horizonTimeReverse_future_horizon,H.horizonTimeReverse_chronoFuture] at q
          exact q
        · have sign:(k u).1=true:=h
          rw [sign] at raw;exact raw.1
      obtain ⟨A,O,N,oo,opN,i,y₀,co,base,Z,_,_,written,owned,_,zero,reg,real⟩:=
        H.the_actual_R20_ordinary_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow S₁ edge k mk u b ord
      let Q:=if b then H else H.horizonTimeReverse
      let P:=fun a:ℝ×(ℝ×ℝ)=>(A.read (Q.flow.eval (if b then a.1 else -a.1) (A.toPhysical (0,(a.2,0))))).2.1
      have converted:∀ᶠ a:ℝ×(ℝ×ℝ) in 𝓝 (0,y₀.val),(k (Z a.2)).1=b ∧ R a.1 (Z a.2) (Z (P a)):=by
        rw [co]
        filter_upwards [real] with a pa
        exact ⟨pa.2.2.1,(signed ((k (Z a.2)).1,H.stationaryPhase a.1 (k (Z a.2)).2) (k (Z (P a))) (pa.2.2.1.trans pa.2.2.2.1.symm)).mpr pa.2.2.2.2⟩
      obtain ⟨W,wO,start,sub,sg,F,run⟩:=actual_local_ordinary_screen_motion_and_its_physical_generator_reading_transfer_to_a_single_open_subroom_of_section_labels O N oo opN i y₀ Z written P (fun x=>(k x).1=b) R (co.symm ▸ zero) (co.symm ▸ reg.mono (fun _ h=>h.continuousAt)) converted
      have inj:InjOn pt N:=by
        intro x hx y hy eq
        let v:N:=⟨x,hx⟩;let w:N:=⟨y,hy⟩
        have get(t:N):(A.read t.val.val.point).2.1=(i.symm t).val:=by
          have g:=owned (i.symm t);rw [i.apply_symm_apply] at g;exact g
        have ee:(i.symm v).val=(i.symm w).val:=(get v).symm.trans ((congrArg (fun m:M=>(A.read m).2.1) eq).trans (get w))
        exact congrArg Subtype.val (i.symm.injective (Subtype.ext ee))
      let T:=W∩dbᶜ
      have geo:geom T:=by
        refine Or.inl ⟨⟨b,fun x h=>sg x h.1⟩,fun _ x _ y e=>inj (sub x.1) (sub y.1) e,?_⟩
        intro x hx t ht tp y _ same
        have no:=(allmark x).1 hx.2 t ht tp
        exact no (by rw [same]; exact hull _ y.property)
      exact ⟨T,F,wO.inter dbcl.isOpen_compl,⟨base ▸ start,orig⟩,geo,fun x hx=>run x hx.1⟩
  choose W F op centers geo reg using charts
  obtain ⟨P,z,g,iv,reads,allTime⟩:=H.the_compact_actual_mixed_finite_edge_globalizes_the_true_local_Killing_steps_with_arbitrarily_many_switches_of_sheet_from_ordinary_no_return_and_injective_separated_corner_origins C compact k (fun x=>(mk x).1) W op (fun x=>⟨x,centers x⟩) F geo
    (fun i x hx=>⟨(reg i x hx).1.symm ▸ hx,(reg i x hx).2.1.self_of_nhds⟩) (fun i x hx=>(reg i x hx).2.2)
  have jc:Continuous (fun a:ℝ×C=>P a.1 a.2):=by
    apply continuous_group_from_the_real_compact_strip P g
    intro x
    obtain ⟨G,matchG,go,xg⟩:=_root_.mem_nhds_iff.mp (reads x x (centers x))
    filter_upwards [go.mem_nhds xg,(reg x x (centers x)).2.1] with a ag cf
    apply cf.congr_of_eventuallyEq
    filter_upwards [go.mem_nhds ag] with b hb
    exact matchG hb
  refine ⟨k,P,mk,jc,z,g,iv,allTime,fun s x same=>(signed ((k x).1,H.stationaryPhase s (k x).2) (k (P s x)) same).mp (allTime s x),?_⟩
  intro s x o original
  have transported:=(H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time).2.2 s (k x).1 (k x).2 o original
  exact (H.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction (allTime s x) _).mp transported

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_whole_actual_R20_mixed_edge_has_one_jointly_continuous_all_time_stationary_action_and_exact_original_ray_origins
