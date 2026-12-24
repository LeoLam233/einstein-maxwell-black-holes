import C30RSeatEndsOrdinaryAction
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_MIXED_FINITE_EDGE_HAS_A_SINGLE_SELECTION_OF_SIGNED_PHYSICAL_GENERATOR_MARKS_WITHOUT_CHOOSING_COORDINATES_OR_REQUIRING_A_GLOBAL_OBSERVER_R3

import TOD6_OTHER_END_ACTUAL_C30R_ANY_POINTWISE_CHOICE_OF_INTRINSIC_PHASE_ON_A_TRUE_ORDINARY_SECTION_RETAINS_ACTUAL_STATIONARY_GENERATOR_INCIDENCE_WITHOUT_A_PRIOR_SMOOTH_CHOICE_OF_INITIAL_VELOCITIES_R3

import TOD6_OTHER_END_ACTUAL_C30R_THE_SELECTED_REAL_SMOOTH_ORDINARY_FINITE_EDGE_OWNS_ITS_CENTERED_OPEN_CHART_AND_SMOOTH_SAME_MARKED_GRAPH_IN_PHYSICAL_EVENTS_ON_AN_ENTIRE_NEIGHBORHOOD_R3

import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_LOCAL_ACTION_ON_A_SELECTED_ORDINARY_EDGE_CHART_IS_ITS_OWN_RECONSTRUCTION_OF_THE_ANGULAR_READING_OF_THE_ORIGINAL_STATIONARY_FLOW_R6

import TOD6_ACTUAL_VISIBLE_FUTURE_HORIZON_DOC_GRAPH_R3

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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

private theorem openOriginalFuture (H:ClassificationInput (M:=M) (S:=S)):IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

theorem IntrinsicMixedFiniteSectionMark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation
    {H:ClassificationInput (M:=M) (S:=S)}{C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))}
    {k:C→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark C k)
    (edge:∀x∈C,x.point∈H.HplusClosed∪H.HminusClosed)(u:C)(b:Bool)(ordinary:u.val.point∈(if b then H.Hplus else H.Hminus)):
    let Q:=if b then H else H.horizonTimeReverse
    ∀ᶠ x:C in 𝓝 u,(k x).1=b ∧ x.val.point∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity x.val.point (k x).2.2:=by
  intro Q
  let point:=fun x:C=>x.val.point
  have pc:Continuous point:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  cases b
  · let P:=chronoPast H.g H.timeDirection H.saturatedEnd
    have past:chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection H.horizonTimeReverse.saturatedEnd=P:=H.horizonTimeReverse_chronoFuture
    have po:IsOpen P:=past ▸ openOriginalFuture H.horizonTimeReverse
    have start:u.val.point∈P:=ordinary.2
    filter_upwards [pc.continuousAt.eventually (po.mem_nhds start)] with x hp
    have no:x.val.point∉H.HplusClosed:=fun h=>h.2 (po.interior_eq.symm ▸ hp)
    have neg:(k x).1=false:=by
      cases s0:(k x).1
      · rfl
      · exact (no ((mk x).2.1.mp s0)).elim
    have low:x.val.point∈H.HminusClosed:=(edge _ x.property).resolve_left no
    have nond:x.val.point∉H.HplusClosed∩H.HminusClosed:=fun d=>no d.1
    have get:=(mk x).2.2.2 nond
    rw [neg] at get
    exact ⟨neg,⟨H.horizonTimeReverse_future_horizon.symm ▸ low,past.symm ▸ hp⟩,get.2.1⟩
  · let F:=chronoFuture H.g H.timeDirection H.saturatedEnd
    have fo:IsOpen F:=openOriginalFuture H
    have start:u.val.point∈F:=ordinary.2
    filter_upwards [pc.continuousAt.eventually (fo.mem_nhds start)] with x hp
    have no:x.val.point∉H.HminusClosed:=fun h=>h.2 (fo.interior_eq.symm ▸ hp)
    have high:x.val.point∈H.HplusClosed:=(edge _ x.property).resolve_right no
    have pos:(k x).1=true:=(mk x).2.1.mpr high
    have nond:x.val.point∉H.HplusClosed∩H.HminusClosed:=fun d=>no d.2
    have get:=(mk x).2.2.2 nond
    rw [pos] at get
    exact ⟨pos,⟨high,hp⟩,get.2.1⟩

theorem the_actual_R20_ordinary_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow
    [T2Space M][SecondCountableTopology M]
    (H:ClassificationInput (M:=M) (S:=S)) (S₁:OriginalC30RSignedDegreeSection H)
    (edge:∀x∈C30RSeatEnds.edgeOf S₁.sectionSet,x.point∈H.HplusClosed∪H.HminusClosed)
    (k:C30RSeatEnds.edgeOf S₁.sectionSet→Bool×(M×SpaceTimeModel))(mk:H.IntrinsicMixedFiniteSectionMark (C30RSeatEnds.edgeOf S₁.sectionSet) k)
    (u:C30RSeatEnds.edgeOf S₁.sectionSet)(b:Bool)(ord:u.val.point∈(if b then H.Hplus else H.Hminus)):
    let p:=u.val.point; let C:=C30RSeatEnds.edgeOf S₁.sectionSet
    let Q:=if b then H else H.horizonTimeReverse;let Y:=ℝ×ℝ;let E:=ℝ×Y
    ∃(A:OriginalNormalizedSmoothNullLeafRoom Q p)(O:Set Y)(N:Set C),IsOpen O ∧ IsOpen N ∧
     ∃(i:O≃ₜN)(y₀:O),y₀.val=0 ∧ (i y₀).val=u ∧
      ∃R:Y→C,R 0=u ∧ ContinuousAt R 0 ∧ (∀y:O,R y.val=(i y).val) ∧
       (∀y:O,(A.read (i y).val.val.point).2.1=y.val) ∧
       let time:=fun s:ℝ=>if b then s else -s
       let P:=fun a:E=>(A.read (Q.flow.eval (time a.1) (A.toPhysical (0,(a.2,0))))).2.1
       P 0=0 ∧ (∀ᶠ y:Y in 𝓝 0,P (0,y)=y) ∧ (∀ᶠ a:E in 𝓝 0,ContDiffAt ℝ ∞ P a) ∧
       ∀ᶠ a:E in 𝓝 0,a.2∈O ∧ P a∈O ∧ (k (R a.2)).1=b ∧ (k (R (P a))).1=b ∧
        H.originalSameOrientedAffineGenerator (H.stationaryPhase a.1 (k (R a.2)).2) (k (R (P a))).2:=by
  classical
  intro p C Q Y E
  have cc:IsCompact C:=S₁.mixed.1
  obtain ⟨A,O,N,oo,opN,_,i,y₀,f,yzero,iu,fzero,smooth,_,owned,graph⟩:=H.every_ordinary_label_of_the_actual_whole_distinguished_finite_edge_gets_a_native_smooth_centered_generator_screen_from_its_own_marked_spacelike_germ S₁.sectionSet S₁.closed S₁.connected S₁.nonempty S₁.mixed u b ord
  let lift:=fun y:Y=>if h:y∈O then (⟨y,h⟩:O) else y₀
  have good(y:O):lift y.val=y:=by simp only [lift,dif_pos y.property]
  have oz:(0:Y)∈O:=yzero ▸ y₀.property
  have l0:lift (0:Y)=y₀:=yzero ▸ good y₀
  have lt:Tendsto lift (𝓝 (0:Y)) (𝓝 y₀):=by
    apply tendsto_subtype_rng.mpr
    have same:(fun y:Y=>(lift y).val)=ᶠ[𝓝 (0:Y)] id:=by
      filter_upwards [oo.mem_nhds oz] with y hy;simp only [lift,dif_pos hy,id_eq]
    have tt:Tendsto id (𝓝 (0:Y)) (𝓝 y₀.val):=yzero.symm ▸ tendsto_id
    exact tt.congr' same.symm
  let R:=fun y:Y=>(i (lift y)).val
  have r0:R 0=u:=by change (i (lift 0)).val=u;rw [l0,iu]
  have rt:Tendsto R (𝓝 (0:Y)) (𝓝 u):=iu ▸ (continuous_subtype_val.comp i.continuous).continuousAt.tendsto.comp lt
  let C₀:=OriginalExteriorSideGerm.point '' C
  have coc:IsCompact C₀:=cc.image OriginalExteriorSideGerm.point_continuous
  have pin:p∈C₀:=⟨u.val,u.property,rfl⟩
  let J:=A.actualTimeAngleSweep;let q:=fun y:Y=>J (f y,y)
  have rep:∀ᶠ y in 𝓝 (0:Y),(R y).val.point=q y:=by
    filter_upwards [lt.eventually graph,oo.mem_nhds oz] with y eq hy
    have vv:(lift y).val=y:=congrArg Subtype.val (good ⟨y,hy⟩)
    change (i (lift y)).val.val.point=J (f y,y)
    change (i (lift y)).val.val.point=A.toPhysical (f y,(y,0))
    simpa only [vv] using eq
  have localMark:=mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge u b ord
  have mark:=rt.eventually localMark
  have ordinary:p∈Q.Hplus:=localMark.self_of_nhds.2.1
  let v:=fun y:Y=>(k (R y)).2.2
  have native:∀ᶠ y in 𝓝 (0:Y),q y∈C₀ ∧ q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (v y):=by
    filter_upwards [rep,mark] with y eq data
    exact eq ▸ (show (R y).val.point∈C₀ ∧ (R y).val.point∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (R y).val.point (v y) from ⟨⟨(R y).val,(R y).property,rfl⟩,data.2.1,data.2.2⟩)
  let Z:=fun a:E=>(A.read (Q.flow.eval a.1 (A.toPhysical (0,(a.2,0))))).2.1
  have stationed:=A.an_arbitrarily_chosen_intrinsic_generator_on_the_genuine_ordinary_section_retains_original_stationary_affine_incidence_to_its_true_receiving_label_even_without_any_continuity_or_smoothness_of_the_initial_mark_selection C₀ coc pin ordinary f fzero smooth v native
  have typed:∀ᶠ y in 𝓝 (0:Y),(q y,v y)=(k (R y)).2:=by
    filter_upwards [rep] with y eq
    exact Prod.ext (eq.symm.trans (mk (R y)).1.symm) rfl
  obtain ⟨reg,zero,_,_⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have z0:Z (0:E)=0:=zero.self_of_nhds
  have zc:ContinuousAt Z (0:E):=reg.self_of_nhds.continuousAt
  have zt:Tendsto Z (𝓝 (0:E)) (𝓝 (0:Y)):=z0 ▸ zc.tendsto
  let time:=fun s:ℝ=>if b then s else -s
  let B:=fun a:E=>(time a.1,a.2)
  have ts:ContDiff ℝ ∞ time:=by
    by_cases hb:b=true
    · have e:time=(id:ℝ→ℝ):=funext fun t=>if_pos hb
      rw [e]; exact contDiff_id
    · have e:time=(Neg.neg:ℝ→ℝ):=funext fun t=>if_neg hb
      rw [e]; exact contDiff_neg
  have bs:ContDiff ℝ ∞ B:=(ts.comp contDiff_fst).prodMk contDiff_snd
  have timezero:time 0=0:=by cases c:b <;> simp only [time,c,Bool.false_eq_true,ite_false,ite_true,neg_zero]
  have b0:B 0=0:=Prod.ext timezero rfl
  have bt:Tendsto B (𝓝 (0:E)) (𝓝 0):=by simpa only [b0] using bs.continuous.tendsto 0
  let P:=Z∘B
  have p0:P 0=0:=by change Z (B 0)=0;rw [b0,z0]
  have pzero:∀ᶠ y:Y in 𝓝 0,P (0,y)=y:=by
    filter_upwards [zero] with y at0
    change Z (time 0,y)=y
    rw [timezero];exact at0
  have pt:Tendsto P (𝓝 (0:E)) (𝓝 (0:Y)):=zt.comp bt
  have snd:Tendsto (Prod.snd:E→Y) (𝓝 (0:E)) (𝓝 (0:Y)):=continuous_snd.tendsto 0
  have rcont:ContinuousAt R 0:=by change Tendsto R _ (𝓝 (R 0)); rw [r0]; exact rt
  refine ⟨A,O,N,oo,opN,i,y₀,yzero,iu,R,r0,rcont,fun z=>congrArg (fun a:O=>(i a).val) (good z),owned,p0,pzero,?_,?_⟩
  · filter_upwards [bt.eventually reg] with a rg
    exact rg.comp a bs.contDiffAt
  · filter_upwards [bt.eventually stationed,snd.eventually typed,pt.eventually typed,snd.eventually mark,pt.eventually mark,snd.eventually (oo.mem_nhds oz),pt.eventually (oo.mem_nhds oz)] with a relation start finish src dst ia ib
    have onRay:Q.originalSameOrientedAffineGenerator (Q.stationaryPhase (time a.1) (k (R a.2)).2) (k (R (P a))).2:=by
      rw [←start,←finish]
      exact relation
    refine ⟨ia,ib,src.1,dst.1,?_⟩
    have convert (j:Bool)(t:ℝ)(z w:M×SpaceTimeModel):
        let H':=if j then H else H.horizonTimeReverse
        H'.originalSameOrientedAffineGenerator (H'.stationaryPhase (if j then t else -t) z) w →
        H.originalSameOrientedAffineGenerator (H.stationaryPhase t z) w:=by
      cases j
      · simp only [Bool.false_eq_true,ite_false]
        rw [H.reversing_the_orientation_and_reversing_the_stationary_time_preserves_the_genuine_full_physical_phase_translation]
        exact (H.every_same_ray_read_for_the_physically_time_reversed_spacetime_is_exactly_the_unreversed_oriented_maximal_affine_relation _ _).mp
      · exact id
    exact convert b a.1 (k (R a.2)).2 (k (R (P a))).2 onRay

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_R20_ordinary_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow
