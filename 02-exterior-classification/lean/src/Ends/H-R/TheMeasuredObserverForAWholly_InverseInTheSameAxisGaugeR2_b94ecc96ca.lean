import C30RSeatEndsTheGenuineMixedAngularIsometryAtlasRecognizesTheSameMaterialCutAndTheSameRegisteredOriginAcrossIndependentPhaseChoicesInItsOwnCoordinates
import C30RSeatEndsOneObserverWritesTheActualTwoMovingMaterialNormalAxesSmoothlyOnItsWholeOpenFootprintR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem the_true_separated_physical_corner_surface_carries_its_actual_ambient_reciprocal_chart_in_its_own_positive_smooth_stationary_angular_metric
    (H:ClassificationInput (M:=M) (S:=S)):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun l:X=>l.val.point
    let I:=𝓘(ℝ,ℝ×ℝ);let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
      let γ:=fun x:X=>fun v w:ℝ×ℝ=>H.g (q x) (mfderiv I STModel q x v) (mfderiv I STModel q x w)
      IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧ (∀x,witnessedPhysicalAngularReader q x) ∧
        (∀x v,v≠0→0<γ x v v) ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>P z.1 z.2) ∧
        (∀s x,q (P s x)=H.flow.eval s (q x)) ∧
        ∀s x v w,γ (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x w)=γ x v w:=by
  classical
  intro X q I P
  choose e r center _ reads writers using the_full_true_separated_bifurcation_surface_has_centered_smooth_physical_screen_rooms_with_the_actual_ambient_angle_reader_and_the_induced_positive_screen_metric H
  obtain ⟨ch,man,_,selected⟩:=the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs e (fun x=>⟨x,center x⟩) (by
    intro i j y hy
    have v:y∈(e i).target:=hy.1
    have z:(e i).symm y∈(e j).source:=hy.2
    let f:=r j∘(q∘(e i).symm)
    have near:∀ᶠ a in 𝓝 y,(e i).symm a∈(e j).source:=( (e i).symm.continuousAt v).eventually ((e j).open_source.mem_nhds z)
    exact ⟨f,near.mono (fun _ hit=>(reads j _ hit).1),contMDiffAt_iff_contDiffAt.mp ((reads j _ z).2.comp y (writers i y v).1)⟩)
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  have coords(x:X):∃i,x∈(e i).source ∧ ContMDiffAt I I ∞ (e i) x ∧ ContMDiffAt I I ∞ (e i).symm (e i x):=by
    obtain ⟨mem,i,eq⟩:=selected x
    let c:=chartAt (ℝ×ℝ) x
    have hi:x∈(e i).source:=eq ▸ mem
    refine ⟨i,hi,?_,?_⟩
    · rw [←eq]
      exact (contMDiffOn_chart (I:=I) (x:=x)).contMDiffAt (c.open_source.mem_nhds mem)
    · rw [←eq]
      exact (contMDiffOn_chart_symm (I:=I) (x:=x)).contMDiffAt (c.open_target.mem_nhds (c.map_source mem))
  have qs:ContMDiff I STModel ∞ q:=by
    intro x
    obtain ⟨i,mem,ee,_⟩:=coords x
    have z:q=ᶠ[𝓝 x] (q∘(e i).symm)∘e i:=((e i).open_source.eventually_mem mem).mono (fun w h=>congrArg q ((e i).left_inv h).symm)
    exact ((writers i _ ((e i).map_source mem)).1.comp x ee).congr_of_eventuallyEq z
  have pos(x:X)(v:ℝ×ℝ)(nv:v≠0):0<H.g (q x) (mfderiv I STModel q x v) (mfderiv I STModel q x v):=by
    obtain ⟨i,h,ee,ss⟩:=coords x
    let c:=e i;let y:=c x
    have left:c.symm y=x:=c.left_inv h
    have src:y∈c.target:=c.map_source h
    have window:c.symm∘c=ᶠ[𝓝 x] id:=(c.open_source.eventually_mem h).mono (fun z hz=>c.left_inv hz)
    have inv:mfderiv I I c.symm y (mfderiv I I c x v)=v:=by
      have m:(mfderiv I I (c.symm∘c) x v:ℝ×ℝ)=(mfderiv I I (id:X→X) x v:ℝ×ℝ):=congrArg (fun D:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>D v) window.mfderiv_eq
      have n:(mfderiv I I (id:X→X) x v:ℝ×ℝ)=v:=by rw [mfderiv_id];rfl
      exact (mfderiv_comp_apply x (ss.mdifferentiableAt (by simp)) (ee.mdifferentiableAt (by simp)) (v:TangentSpace I x)).symm.trans (m.trans n)
    have live:mfderiv I I c x v≠0:=fun no=>nv (by rw [←inv,no,map_zero])
    have f:(q∘c.symm)∘c=ᶠ[𝓝 x] q:=window.mono (fun m hm=>congrArg q hm)
    have chain:mfderiv I STModel (q∘c.symm) y (mfderiv I I c x v)=mfderiv I STModel q x v:=by
      have m:(mfderiv I STModel ((q∘c.symm)∘c) x v:SpaceTimeModel)=(mfderiv I STModel q x v:SpaceTimeModel):=congrArg (fun D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel=>D v) f.mfderiv_eq
      exact (mfderiv_comp_apply x ((writers i _ src).1.mdifferentiableAt (by simp)) (ee.mdifferentiableAt (by simp)) (v:TangentSpace I x)).symm.trans m
    have p:=(writers i _ src).2 (mfderiv I I c x v) live
    change 0<H.g (q (c.symm y)) _ _ at p
    rw [chain,left] at p
    exact p
  obtain ⟨pc,_,_,phys⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  let L:=fun z:ℝ×X=>P z.1 z.2
  let φ:=fun z:ℝ×X=>H.flow.eval z.1 (q z.2)
  have φs:ContMDiff (RModel.prod I) STModel ∞ φ:=H.flow_smooth.comp (contMDiff_fst.prodMk (qs.comp contMDiff_snd))
  have fx(z:ℝ×X):q (L z)=φ z:=phys z.1 z.2
  have act:ContMDiff (RModel.prod I) I ∞ L:=by
    intro z
    obtain ⟨i,hit,_,back⟩:=coords (L z)
    have n:∀ᶠ v in 𝓝 z,L v∈(e i).source:=pc.continuousAt.eventually ((e i).open_source.mem_nhds hit)
    have germ:L=ᶠ[𝓝 z] (e i).symm∘((r i)∘φ):=by
      filter_upwards [n] with v hv
      change L v=(e i).symm (r i (φ v));rw [←fx,←(reads i _ hv).1];exact ((e i).left_inv hv).symm
    have d:ContMDiffAt STModel I ∞ (r i) (φ z):=fx z ▸ (reads i _ hit).2
    have v:e i (L z)=r i (φ z):=(reads i _ hit).1.trans (congrArg (r i) (fx z))
    exact ((show ContMDiffAt I I ∞ (e i).symm (r i (φ z)) from v ▸ back).comp z (d.comp z (φs z))).congr_of_eventuallyEq germ
  have wr(x:X):witnessedPhysicalAngularReader q x:=by
    obtain ⟨mem,i,eq⟩:=selected x
    have hi:x∈(e i).source:=eq ▸ mem
    refine ⟨qs x,r i,(reads i x hi).2,?_⟩
    filter_upwards [(e i).open_source.eventually_mem hi] with y hy
    rw [eq];exact ((reads i y hy).1).symm
  refine ⟨ch,man,qs,wr,pos,act,phys,?_⟩
  intro s x v w
  have ps:ContMDiff I I ∞ (P s):=act.comp (contMDiff_const.prodMk contMDiff_id)
  have fs:ContMDiff STModel STModel ∞ (H.flow.eval s):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have eq:q∘P s=(H.flow.eval s)∘q:=funext (phys s)
  have dx(z:ℝ×ℝ):mfderiv I STModel q (P s x) (mfderiv I I (P s) x z)=H.framePush s (q x) (mfderiv I STModel q x z):=by
    have m:(mfderiv I STModel (q∘P s) x z:SpaceTimeModel)=(mfderiv I STModel ((H.flow.eval s)∘q) x z:SpaceTimeModel):=congrArg (fun F:X→M=>(mfderiv I STModel F x (z:TangentSpace I x):SpaceTimeModel)) eq
    exact (mfderiv_comp_apply x ((qs _).mdifferentiableAt (by simp)) ((ps _).mdifferentiableAt (by simp)) (z:TangentSpace I x)).symm.trans (m.trans (mfderiv_comp_apply x ((fs _).mdifferentiableAt (by simp)) ((qs _).mdifferentiableAt (by simp)) (z:TangentSpace I x)))
  change H.g (q (P s x)) _ _=_
  have loc:q (P s x)=H.flow.eval s (q x):=phys s x
  calc
    _=H.g (q (P s x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg₂ (fun a b:SpaceTimeModel=>H.g (q (P s x)) a b) (dx v) (dx w)
    _=H.g (H.flow.eval s (q x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg (fun m:M=>H.g m (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w))) loc
    _=_:=((H.metric_stationary s).2 _ _ _).symm

theorem the_one_actual_observer_of_an_original_compact_attained_corner_body_keeps_its_very_own_ambient_reciprocal_positive_metric_and_native_physical_normal_legs
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point;let I:=𝓘(ℝ,ℝ×ℝ)
    let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
      ∃(O:Set M)(W:(p:M)→TVec p)(h:X→ℝ),IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧ (∀x,witnessedPhysicalAngularReader q x) ∧
      (∀x (v:ℝ×ℝ),v≠0→0<H.g (q x) (mfderiv I STModel q x v) (mfderiv I STModel q x v)) ∧
      ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>P z.1 z.2) ∧
      (∀s x v w,let γ:=fun m:X=>fun v w:ℝ×ℝ=>H.g (q m) (mfderiv I STModel q m v) (mfderiv I STModel q m w)
        γ (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x w)=γ x v w) ∧
      IsOpen O ∧ q '' K⊆O ∧ (∀p∈O,FutureTimelike H.g H.timeDirection p (W p)) ∧
      (∀m,0<h m) ∧ (∀m,q m∈O→H.g (q m) (W (q m)) ((B m).gaugedOutgoing (h m))= -1) ∧ TrueMeasuredBoostSystem H B ∧
      ∀l:X,q l∈O→(ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) ((B m).gaugedOutgoing (h m))) l ∧
                     ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) ((B m).gaugedIncoming (h m))) l) ∧
        let A:=B l;let Y:=OriginalCornerTransversePlane A.room.axis;let p:=q l;let e:=extChartAt STModel p
        let Q:=A.room.actualAngularLipImmersion;let η:=A.room.actualDoubleAngle∘q
        let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
        ∃a b:Y→ℝ,ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧ 0<a 0 ∧ 0<b 0 ∧ η l=0 ∧ ContMDiffAt I 𝓘(ℝ,Y) ∞ η l ∧
          ∀ᶠ m:X in 𝓝 l,∀u v:ℝ,
            (q m,u • (B m).gaugedOutgoing (h m)+v • (B m).gaugedIncoming (h m))=
             (Q (η m),chartBackward p (Q (η m)) (u • (a (η m) • col true (η m))+v • (b (η m) • col false (η m)))):=by
  classical
  intro X q I P
  obtain ⟨ch,man,qs,wr,pos,act,_,iso⟩:=the_true_separated_physical_corner_surface_carries_its_actual_ambient_reciprocal_chart_in_its_own_positive_smooth_stationary_angular_metric H
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  obtain ⟨O,W,h,oo,ko,ws,wsign,hp,_,hread,boost,localAxes⟩:=
    every_compact_set_of_the_original_separated_bifurcation_surface_has_one_positive_observer_gauge_on_its_actual_moving_axes_with_one_all_time_true_boost_system H K kc B
  refine ⟨ch,O,W,h,man,qs,wr,pos,act,iso,oo,ko,wsign,hp,hread,boost,?_⟩
  intro l hl
  let A:=B l;let p:=q l;let e:=extChartAt STModel p
  let Y:=OriginalCornerTransversePlane A.room.axis;let IY:=𝓘(ℝ,Y×ℝ);let J:=A.room.actualAngularLipImmersion
  let r:=A.room.actualDoubleAngle;let angle:=r∘q
  let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
  let col:=fun (i:Bool)(y:Y)=>mfderiv IY STModel (A.foot i).flow (y,0) ((0,1):Y×ℝ)
  let g:=chartB (coordTensor H.g p)
  let a:=fun y:Y=>(-g (e (J y)) (writtenTime W p (e (J y))) (k true y))⁻¹
  let b:=fun y:Y=>(2*g (e (J y)) (a y • k true y) (k false y))⁻¹
  obtain ⟨_,r0,_,rs⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
  have angle0:angle l=0:=r0
  have ang:ContMDiffAt I 𝓘(ℝ,Y) ∞ angle l:=rs.self_of_nhds.1.comp l (qs l)
  have at0:Tendsto angle (𝓝 l) (𝓝 0):=angle0 ▸ ang.continuousAt.tendsto
  obtain ⟨Ω,N,_,_,no,ln,σ,points,read⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image l.val l.property
  have mark:∀ᶠ m:X in 𝓝 l,q m=J (angle m) ∧ m.val.germ=𝓝[A.side] (J (angle m)):=by
    filter_upwards [no.eventually_mem ln] with m hm
    let v:N:=⟨m,hm⟩
    let y:=σ.symm v
    have yv:y.val=angle m:=read v
    have lab:(σ y).val=m:=congrArg Subtype.val (σ.apply_symm_apply v)
    have right:=points y
    change q (σ y).val=J y.val ∧ (σ y).val.val.germ=𝓝[A.side] (J y.val) ∧ _ at right
    rw [lab,yv] at right
    exact ⟨right.1,right.2.1⟩
  have measured:=in_an_actual_original_double_end_room_the_same_spacetime_observer_writes_both_normalized_null_legs_as_smooth_positive_multiples_of_its_true_foot_columns A W ws
    (original_observer_pairs_strictly_negatively_with_the_actual_marked_outgoing_axis A _ (wsign _ hl))
  have normed:=localAxes l A hl
  have zero:=measured.self_of_nhds
  have da:ContDiffAt ℝ ∞ (fun y:Y=>a y • k true y) 0:=zero.2.2.2.2.2.2.1
  have db:ContDiffAt ℝ ∞ (fun y:Y=>b y • k false y) 0:=zero.2.2.2.2.2.2.2.1
  have live:∀ᶠ m:X in 𝓝 l,
      chartForward p (q m) ((B m).gaugedOutgoing (h m))=a (angle m) • k true (angle m) ∧
      chartForward p (q m) ((B m).gaugedIncoming (h m))=b (angle m) • k false (angle m):=by
    filter_upwards [mark,at0.eventually measured,at0.eventually normed] with m mm pr ax
    let y:=angle m
    obtain ⟨_,colRead,_,_,_,_,_,_,aa,bb,_⟩:=pr
    obtain ⟨v,n⟩:=ax m mm.1 mm.2
    have physicalA:a y=(-H.g (q m) (W (q m)) (col true y))⁻¹:=by rw [mm.1];exact aa
    have physicalB:b y=(2*H.g (q m) (a y • col true y) (col false y))⁻¹:=by rw [mm.1];exact bb
    have v':a y • col true y=(B m).gaugedOutgoing (h m):=by rw [physicalA];exact v
    have n':b y • col false y=(B m).gaugedIncoming (h m):=by rw [physicalB,physicalA];exact n
    have foot(i:Bool):k i y=chartForward p (q m) (col i y):=by rw [mm.1];exact colRead i
    constructor
    · rw [←v']
      exact ((chartForward p (q m)).map_smul (a y) (col true y)).trans
        (congrArg (fun v : SpaceTimeModel => a y • v) (foot true).symm)
    · rw [←n']
      exact ((chartForward p (q m)).map_smul (b y) (col false y)).trans
        (congrArg (fun v : SpaceTimeModel => b y • v) (foot false).symm)
  have sa:ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun y:Y=>a y • k true y) (angle l):=by
    rw [angle0];exact contMDiffAt_iff_contDiffAt.mpr da
  have sb:ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun y:Y=>b y • k false y) (angle l):=by
    rw [angle0];exact contMDiffAt_iff_contDiffAt.mpr db
  refine ⟨⟨(sa.comp l ang).congr_of_eventuallyEq (live.mono (fun _ h=>h.1)),(sb.comp l ang).congr_of_eventuallyEq (live.mono (fun _ h=>h.2))⟩,a,b,
    zero.2.2.2.2.1,zero.2.2.2.2.2.1,zero.2.2.1,zero.2.2.2.1,angle0,ang,?_⟩
  have baseWin:∀ᶠ m:X in 𝓝 l,q m∈e.source:=(qs l).continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  filter_upwards [live,mark,baseWin] with m frame mm hx
  intro u v
  let K:=(B m).gaugedOutgoing (h m);let N:=(B m).gaugedIncoming (h m)
  let F : M → M × SpaceTimeModel := fun x:M=>(x,chartBackward p x (u • (a (angle m) • k true (angle m))+v • (b (angle m) • k false (angle m))))
  have first : ((q m,u • K+v • N) : M × SpaceTimeModel)=F (q m):=by
      refine Prod.ext (show q m=(F (q m)).1 from rfl) ?_
      change u • K+v • N=chartBackward p (q m) (u • (a (angle m) • k true (angle m))+v • (b (angle m) • k false (angle m)))
      rw [←frame.1,←frame.2,map_add,map_smul,map_smul,chartBackward_forward p (q m) hx,chartBackward_forward p (q m) hx]
  exact first.trans (congrArg F mm.1)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_actual_observer_of_an_original_compact_attained_corner_body_keeps_its_very_own_ambient_reciprocal_positive_metric_and_native_physical_normal_legs
