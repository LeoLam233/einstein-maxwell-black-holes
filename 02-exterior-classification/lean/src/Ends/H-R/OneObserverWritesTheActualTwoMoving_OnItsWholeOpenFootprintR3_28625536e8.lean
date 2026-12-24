import C30RSeatEndsEveryCompactMaterialOriginSetHasOneFutureObserverAndCanonicalPositiveAxes
import C30RSeatEndsTheRealObserverMakesTheNormalizedMovingCornerFrameSmoothThroughoutOneRoom
import C30RSeatEndsTrueSeparatedOriginsCarryTheirOwnSmoothAngularKillingIsometries
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- One observer gauge produces both genuine moving normal fields, for the
same angular manifold on which the physical Killing flow is isometric. The
initial markings may have no regularity whatsoever. The two written fields
are smooth at each true separated point of an open region containing K. -/
theorem there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point;let I:=𝓘(ℝ,ℝ×ℝ)
    let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
      ∃(O:Set M)(W:(p:M)→TVec p)(h:X→ℝ),IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧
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
  obtain ⟨ch,man,qs,_,act,_,iso⟩:=the_original_separated_bifurcation_origins_have_their_own_smooth_two_dimensional_structure_and_the_actual_stationary_flow_acts_smoothly_by_isometries_of_their_true_induced_metric H
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  obtain ⟨O,W,h,oo,ko,ws,wsign,hp,_,hread,boost,localAxes⟩:=
    every_compact_set_of_the_original_separated_bifurcation_surface_has_one_positive_observer_gauge_on_its_actual_moving_axes_with_one_all_time_true_boost_system H K kc B
  refine ⟨ch,O,W,h,man,qs,act,iso,oo,ko,wsign,hp,hread,boost,?_⟩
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
#print axioms EMClassification.C30RSeatEnds.there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family
