import C30RSeatEndsOriginalOriginAtlas
import C30RSeatEndsSmoothObserverGerm
import C30RSeatEndsPeriodicFrame
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem actual_observer_in_one_R20_native_room
    {H:ClassificationInput (M:=M) (S:=S)}(S₁:OriginalC30RSignedDegreeSection H)
    (F:ℝ→edgeOf S₁.sectionSet→edgeOf S₁.sectionSet)
    (k:edgeOf S₁.sectionSet→Bool×(M×SpaceTimeModel))(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf S₁.sectionSet) k)
    (exactP:∀s x y,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k y) ↔ y=F s x)
    (b:Bool)(W:(m:M)→TVec m)
    (u:edgeOf S₁.sectionSet)(ord:u.val.point∈(if b then H.Hplus else H.Hminus))
    (aff:let Q:=if b then H else H.horizonTimeReverse
        ∀p∈(OriginalExteriorSideGerm.point '' edgeOf S₁.sectionSet),p∈Q.Hplus→∀(A:OriginalNormalizedSmoothNullLeafRoom Q p)(f:(ℝ×ℝ)→ℝ),f 0=0→ContDiffAt ℝ ∞ f 0→
       let J:=A.actualTimeAngleSweep;let q:=fun y:ℝ×ℝ=>J (f y,y)
       let P:=fun a:OriginalOneSheetWidePlane=>(A.read (Q.flow.eval a.1 (J (0,a.2)))).2.1
       ∀v:(ℝ×ℝ)→SpaceTimeModel,(∀ᶠ y in 𝓝 (0:ℝ×ℝ),q y∈OriginalExteriorSideGerm.point '' edgeOf S₁.sectionSet ∧ q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (v y))→
       let Z:(ℝ×ℝ)→M×SpaceTimeModel:=fun y=>(q y,horizonObserverNormalize (Q.g (q y)) (v y) (W (q y)))
       ∃a:OriginalOneSheetWidePlane→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧ ∀ᶠ w in 𝓝 (0:OriginalOneSheetWidePlane),ActualAffineRead Q (Q.stationaryPhase w.1 (Z w.2)) (Z (P w)) (a w)):
    let Q:=if b then H else H.horizonTimeReverse
    let L:edgeOf S₁.sectionSet→M×SpaceTimeModel:=fun x=>(x.val.point,horizonObserverNormalize (Q.g x.val.point) (k x).2.2 (W x.val.point))
    let Y:=ℝ×ℝ;let E:=ℝ×Y
         ∃(A:OriginalNormalizedSmoothNullLeafRoom Q u.val.point)(O:Set Y)(N:Set (edgeOf S₁.sectionSet)),IsOpen O ∧ IsOpen N ∧
          ∃(i:O≃ₜN)(y₀:O),y₀.val=0 ∧ (i y₀).val=u ∧
           ∃R:Y→edgeOf S₁.sectionSet,R 0=u ∧ (∀y:O,R y.val=(i y).val) ∧
            let Z:=fun a:E=>(A.read (Q.flow.eval a.1 (A.toPhysical (0,(a.2,0))))).2.1
            ∃a:E→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧ ∀ᶠ w:E in 𝓝 0,
              F (orientedStationaryTime b w.1) (R w.2)=R (Z w) ∧
              ActualAffineRead Q (Q.stationaryPhase w.1 (L (R w.2))) (L (F (orientedStationaryTime b w.1) (R w.2))) (a w):=by
  classical
  intro Q L Y E
  let C:=edgeOf S₁.sectionSet
  let C₀:=OriginalExteriorSideGerm.point '' C
  let p:=u.val.point
  have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons S₁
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
  let v:Y→SpaceTimeModel:=fun y:Y=>(k (R y)).2.2
  have native:∀ᶠ y in 𝓝 (0:Y),q y∈C₀ ∧ q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (v y):=by
    filter_upwards [rep,mark] with y eq data
    exact eq ▸ (show (R y).val.point∈C₀ ∧ (R y).val.point∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (R y).val.point (v y) from ⟨⟨(R y).val,(R y).property,rfl⟩,data.2.1,data.2.2⟩)
  let Z:=fun a:E=>(A.read (Q.flow.eval a.1 (A.toPhysical (0,(a.2,0))))).2.1
  have stationed:=A.an_arbitrarily_chosen_intrinsic_generator_on_the_genuine_ordinary_section_retains_original_stationary_affine_incidence_to_its_true_receiving_label_even_without_any_continuity_or_smoothness_of_the_initial_mark_selection C₀ (S₁.mixed.1.image OriginalExteriorSideGerm.point_continuous) pin ordinary f fzero smooth v native
  have typed:∀ᶠ y in 𝓝 (0:Y),(q y,v y)=(k (R y)).2:=by
    filter_upwards [rep] with y eq
    exact Prod.ext (eq.symm.trans (mk (R y)).1.symm) rfl
  obtain ⟨reg,zero,_,_⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have z0:Z (0:E)=0:=zero.self_of_nhds
  have zc:ContinuousAt Z (0:E):=reg.self_of_nhds.continuousAt
  have zt:Tendsto Z (𝓝 (0:E)) (𝓝 (0:Y)):=z0 ▸ zc.tendsto
  have snd:Tendsto (Prod.snd:E→Y) (𝓝 (0:E)) (𝓝 (0:Y)):=continuous_snd.tendsto 0
  obtain ⟨a,ac,actual⟩:=aff p pin ordinary A f fzero smooth v native
  let Zloc:Y→M×SpaceTimeModel:=fun y:Y=>(q y,horizonObserverNormalize (Q.g (q y)) (v y) (W (q y)))
  have normeq:∀ᶠ y in 𝓝 (0:Y),Zloc y=L (R y):=by
    filter_upwards [rep] with y h
    change (q y,horizonObserverNormalize (Q.g (q y)) (v y) (W (q y)))=((R y).val.point,horizonObserverNormalize (Q.g (R y).val.point) (v y) (W (R y).val.point))
    rw [h]
  have raw:∀ᶠ w:E in 𝓝 0,F (orientedStationaryTime b w.1) (R w.2)=R (Z w):=by
    filter_upwards [stationed,snd.eventually typed,zt.eventually typed,snd.eventually mark,zt.eventually mark] with w reach src dst sg tg
    have rel:Q.originalSameOrientedAffineGenerator (Q.stationaryPhase w.1 (k (R w.2)).2) (k (R (Z w))).2:=by rw [←src,←dst];exact reach
    have conv(j:Bool)(s:ℝ)(z w:M×SpaceTimeModel):
        let J:=if j then H else H.horizonTimeReverse
        J.originalSameOrientedAffineGenerator (J.stationaryPhase s z) w → H.originalSameOrientedAffineGenerator (H.stationaryPhase (orientedStationaryTime j s) z) w:=by
      cases j
      · change H.horizonTimeReverse.originalSameOrientedAffineGenerator (H.horizonTimeReverse.stationaryPhase s z) w → H.originalSameOrientedAffineGenerator (H.stationaryPhase (-s) z) w
        exact (H.every_same_ray_read_for_the_physically_time_reversed_spacetime_is_exactly_the_unreversed_oriented_maximal_affine_relation _ _).mp
      · exact id
    have walk:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k (R w.2)).1,H.stationaryPhase (orientedStationaryTime b w.1) (k (R w.2)).2) (k (R (Z w))):=
      (H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.2.1 ((k (R w.2)).1,H.stationaryPhase (orientedStationaryTime b w.1) (k (R w.2)).2) (k (R (Z w))) (sg.1.trans tg.1.symm)).mpr (conv b _ _ _ rel)
    exact ((exactP (orientedStationaryTime b w.1) (R w.2) (R (Z w))).mp walk).symm
  refine ⟨A,O,N,oo,opN,i,y₀,yzero,iu,R,r0,fun z=>congrArg (fun x:O=>(i x).val) (good z),a,ac,?_⟩
  filter_upwards [raw,actual,snd.eventually normeq,zt.eventually normeq] with w fw exactRead src dst
  refine ⟨fw,?_⟩
  change ActualAffineRead Q (Q.stationaryPhase w.1 (Zloc w.2)) (Zloc (Z w)) (a w) at exactRead
  rwa [fw,←src,←dst]
end
end EMClassification.C30RSeatEnds
