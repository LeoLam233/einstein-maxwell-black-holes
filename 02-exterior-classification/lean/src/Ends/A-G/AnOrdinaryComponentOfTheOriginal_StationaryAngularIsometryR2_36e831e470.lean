import C30RSeatEndsGenuineOrientedTimeSheet
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- C30R's actual material coordinates on every pure component of the
one degree-one section, on the whole stationary clock. Both the time
tangent and unique outward null are genuine spacetime columns, with
the correct sign on the original future or past component. They come from
that same native angular metric and the same four-dimensional isometry. -/
theorem each_ordinary_component_of_the_same_signed_section_carries_the_actual_affine_return_on_its_own_generator_parameter_together_with_the_full_genuine_spacetime_and_angular_clock
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun x:C=>x.val.val.point
    ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(p:M)→TVec p),
     H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
      (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
     let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
     ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ)(K:ℝ×C→ℝ),
      letI:ChartedSpace (ℝ×ℝ) C:=chart
      ActualOriginalOrientedGNCClockData H Q up q L P B h K ∧
      (∀s t y,K (t+s,P s y)=readLift (B s y) (K (t,y))) ∧
      (∀s y,0<(B s y).2):=by
  classical
  intro C Q q
  obtain ⟨k,W,mk,wt,cx,P,B,h,man,zp,gp,ps,positive,isom,qs,seeds,pay,bs,bz,bg,op,us,sh,sl,co,geom,E,forward,angles,ks,originSmooth,kr,rk⟩:=
    every_true_single_component_of_the_original_section_owns_its_whole_actual_immersed_null_sheet_with_its_metric_equal_to_the_original_positive_screen_and_its_entire_smooth_stationary_time R c up ord
  letI native:ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI smooth:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let γ:=H.actualOrdinarySectionForm q
  let d:=fun s y=>B s (P (-s) y);let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
  let U:=regularPhysicalSheetTime P d h;let K:=fun w:ℝ×C=>(E.symm w).val.1
  let V:=fun w:ℝ×C=>(H.originalCenteredAffinePhase (L w.2) (K w)).1
  let D:=fun w=>mfderiv A STModel V w
  have origin(y:C):Q.g (L y).1 (L y).2 (L y).2=0 ∧ Q.g (L y).1 (L y).2 (Q.timeDirection (L y).1)<0:=by
    have data:=(mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (ord _ y.property)).self_of_nhds
    let v:TVec (q y):=(k y.val).2.2
    have m:Q.trueOrientedOrdinaryHorizonVelocity (q y) v:=data.2.2
    obtain ⟨b,bp,sv⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) data.2.1 v v (W (q y)) m (Or.inl m) (wt y.val)).1
    let g:ChartBilinear:=Q.g (q y);let vv:SpaceTimeModel:=v;let T:SpaceTimeModel:=Q.timeDirection (q y)
    have null:g vv vv=0:=m.1
    have neg:g vv T<0:=m.2.1
    change g (horizonObserverNormalize g vv _) (horizonObserverNormalize g vv _)=0 ∧ g (horizonObserverNormalize g vv _) T<0
    change g (horizonObserverNormalize g vv _) (horizonObserverNormalize g vv _)=0 ∧ g (horizonObserverNormalize g vv _) T<0
    change horizonObserverNormalize g vv (W (q y))=b • vv at sv
    rw [sv]
    simp only [map_smul,smul_apply,smul_eq_mul,null,mul_zero, true_and]
    exact mul_neg_of_pos_of_neg bp neg
  have phase:=the_true_material_velocity_on_the_whole_attained_affine_clock_domain_is_future_null_for_the_correct_original_horizon_orientation H up P B L zp gp (fun s y=>(pay s y).1) origin
  obtain ⟨vs,ir,metric,action,swift⟩:=the_actual_smooth_inverse_material_clock_gives_an_entire_immersed_time_parametrization_with_its_original_light_speed_metric_and_stationary_action
    H (orientedStationaryTime up) P G L U K Ω geom.1 geom.2.2
    (fun s w hw=>⟨(geom.2.1 s w hw).1,rfl,(geom.2.1 s w hw).2,sh s w hw⟩)
    (fun w hw=>(phase w hw).1) us sl ks (fun w=>kr w.1 w.2) rk
  have speed(w:ℝ×C):∃a>0,HasDerivAt (fun t:ℝ=>K (t,w.2)) a w.1 ∧
      D w (1,0)=a • (H.originalCenteredAffinePhase (L w.2) (K w)).2 ∧ Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0:=by
    obtain ⟨a,ap,dr,vel⟩:=swift w.1 w.2
    let emb:=fun t:ℝ=>(t,w.2)
    have dt:MDifferentiableAt RModel A emb w.1:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have dd:mfderiv RModel A emb w.1 (1:ℝ)=(1,0):=by
      change mfderiv RModel A (fun t:ℝ=>(id t,(fun _:ℝ=>w.2) t)) w.1 (1:ℝ)=_
      rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const];rfl
    have dvel:=mfderiv_comp_apply w.1 (vs.mdifferentiable (by decide) w) dt (1:ℝ)
    change velocity (fun t:ℝ=>V (t,w.2)) w.1=D w (mfderiv RModel A emb w.1 (1:ℝ)) at dvel
    have truev:D w (1,0)=a • (H.originalCenteredAffinePhase (L w.2) (K w)).2:=(congrArg (D w) dd).symm.trans (dvel.symm.trans vel)
    refine ⟨a,ap,dr,truev,?_⟩
    let g:ChartBilinear:=Q.g (V w)
    let T:SpaceTimeModel:=Q.timeDirection (V w)
    let v:SpaceTimeModel:=(H.originalCenteredAffinePhase (L w.2) (K w)).2
    have neg:g v T<0:=(phase _ (kr w.1 w.2).1).2.2
    change g (D w (1,0)) T<0
    rw [truev]
    simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg ap neg
  have sign(w:ℝ×C):Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0:=by obtain ⟨_,_,_,_,e⟩:=speed w;exact e
  have same:Q.g=H.g:=by cases up <;> rfl
  have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
  have ss(s:ℝ):ContMDiff I I ∞ (P s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨N,pr,tr⟩:=genuine_stationary_spacetime_time_translation_and_angular_motion_transport_the_whole_unique_transverse_light_normal_of_the_true_clock_cuts Q P V id γ zp gp ss vs
    (fun s w=>by change V (w.1+s,P s w.2)=Q.flow.eval s (V w);rw [ef];exact action s w) (fun w a b=>by rw [same];exact metric w a b) positive sign
  have in0(y:C):((0:ℝ),y)∈Ω:=by exact ⟨0,congrArg Prod.fst (bz (P (-0) y))⟩
  have old:ContMDiff I RModel ∞ (fun y:C=>U (0,y)) ∧ ∀y:C,V (U (0,y),y)=q y:=by
    constructor
    · exact fun y=>(us (0,y) (in0 y)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    · intro y
      have tt:K (U (0,y),y)=0:=rk _ (in0 y)
      change (H.originalCenteredAffinePhase (L y) (K (U (0,y),y))).1=q y
      rw [tt]
      exact congrArg Prod.fst (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)).2.2.1
  refine ⟨k,W,mk,wt,cx,P,B,h,K,?_,?_,?_⟩
  · refine ⟨man,zp,gp,ps,fun s y=>(pay s y).1,positive,isom,qs,ks,?_,rk,vs,ir,metric,action,speed,old,N,pr,?_⟩
    · exact fun w=>kr w.1 w.2
    · intro s w
      have e:Q.stationaryPhase s (V w,N w)=H.stationaryPhase (orientedStationaryTime up s) (V w,N w):=by cases up <;> rfl
      exact e.symm.trans (tr s w)
  · intro s t y
    let w:ℝ×C:=(K (t,y),y)
    have inw:w∈Ω:=(kr t y).1
    have invw:=rk (G s w) ((geom.2.1 s w inw).1)
    rw [sh s w inw,(kr t y).2] at invw
    have back:P (-s) (P s y)=y:=by rw [←gp,neg_add_cancel,zp]
    change K (t+s,P s y)=readLift (B s (P (-s) (P s y))) (K (t,y)) at invw
    rwa [back] at invw
  · intro s y
    exact (pay s y).1.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_ordinary_component_of_the_same_signed_section_carries_the_actual_affine_return_on_its_own_generator_parameter_together_with_the_full_genuine_spacetime_and_angular_clock