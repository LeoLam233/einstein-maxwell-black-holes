import C30RSeatEndsOriginalOriginAtlas
import C30RSeatEndsMixedOrdinary
import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_STATIONARY_MOTION_IN_THE_SAME_ORDINARY_ROOM_HAS_A_JOINTLY_SMOOTH_NATIVE_TIME_READING_WITH_POSITIVE_VERTICAL_SPEED_AND_EXACTLY_UNCHANGED_ANGULAR_READING_ALONG_THE_SOURCE_LEAF_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- No invariance of the cut itself is used.  Near any ordinary mark in a
mixed component, the true angular reading of its moved CUT MARK is that of
the translated original physical event. Their native clocks may differ.
The same conclusion works for a past mark with its original, unreversed
stationary time s. -/
theorem at_every_true_ordinary_mark_of_the_mixed_original_edge_the_unique_full_signed_action_reads_the_actual_four_dimensional_stationary_motion_in_its_own_receiving_screen
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (what:∀s x y,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k y) ↔ y=P s x)
    (p:edgeOf R.sectionSet)(sg:Bool)(ord:p.val.point∈(if sg then H.Hplus else H.Hminus)):
    let E:=edgeOf R.sectionSet;let Y:=ℝ×ℝ;let q:=fun z:E=>z.val.point
    let Q:=if sg then H else H.horizonTimeReverse
    ∃A:OriginalNormalizedSmoothNullLeafRoom Q (q p),
      let r:=fun z:M=>(A.read z).2.1
      (∀ᶠ x:E in 𝓝 p,q x∈Q.Hplus) ∧
      (∀ᶠ z:ℝ×E in 𝓝 ((0:ℝ),p),r (q (P z.1 z.2))=r (H.flow.eval z.1 (q z.2))) ∧
      ∃(O:Set Y)(N:Set E)(i:O≃ₜN),IsOpen O ∧ IsOpen N ∧ p∈N ∧
       ∀u:O,r (q (i u).val)=u.val:=by
  classical
  intro E Y q Q
  let time:=fun s:ℝ=>if sg then s else -s
  have time0:time 0=0:=by cases sg <;> simp [time]
  have ct:Continuous time:=by cases sg <;> simp only [time,Bool.false_eq_true,ite_false,ite_true]; all_goals fun_prop
  have tm(s:ℝ)(m:M):Q.flow.eval (time s) m=H.flow.eval s m:=by
    cases sg
    · change H.flow.eval (-(-s)) m=H.flow.eval s m
      rw [neg_neg]
    · rfl
  have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
  have mk0:=mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge p sg ord
  obtain ⟨A,O,N,oO,oN,i,y₀,zero,base,Z,at0,_,written,angle,_,_,_,signed⟩:=
    H.the_actual_R20_ordinary_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow R edge k mk p sg ord
  let r:=fun z:M=>(A.read z).2.1
  let G:=fun a:ℝ×Y=>r (Q.flow.eval (time a.1) (A.toPhysical (0,(a.2,0))))
  have n0:p∈N:=base ▸ (i y₀).property
  have readHere(x:E)(h:x∈N):r (q x)∈O ∧ Z (r (q x))=x:=by
    let n:N:=⟨x,h⟩;let y:O:=i.symm n
    have back:(i y).val=x:=congrArg Subtype.val (i.apply_symm_apply n)
    have val:r (q x)=y.val:=back ▸ angle y
    exact ⟨val.symm ▸ y.property,val.symm ▸ (written y).trans back⟩
  have pc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have qz:r (q p)=0:=congrArg (fun v:OriginalGeneratorTubeParameters=>v.2.1) A.read_center
  have rt:Tendsto (r∘q) (𝓝 p) (𝓝 0):=by
    have rv:ContMDiffAt STModel 𝓘(ℝ,Y) ∞ r (q p):=(show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,Y) ∞ (fun v:OriginalGeneratorTubeParameters=>v.2.1) (A.read (q p)) from contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ A.smooth_read.self_of_nhds
    exact qz ▸ (rv.continuousAt.tendsto.comp (pc.tendsto p))
  have q1:Tendsto (fun a:ℝ×E=>q a.2) (𝓝 ((0:ℝ),p)) (𝓝 (q p)):=(pc.comp continuous_snd).tendsto _
  have raw:Tendsto (fun a:ℝ×E=>A.read (q a.2)) (𝓝 ((0:ℝ),p)) (𝓝 0):=A.read_center ▸ (A.smooth_read.self_of_nhds.continuousAt.tendsto.comp q1)
  have fstT:Tendsto (Prod.fst:ℝ×E→ℝ) (𝓝 ((0:ℝ),p)) (𝓝 0):=continuous_fst.tendsto _
  have sndT:Tendsto (Prod.snd:ℝ×E→E) (𝓝 ((0:ℝ),p)) (𝓝 p):=continuous_snd.tendsto _
  have rin:Tendsto (fun a:ℝ×E=>(a.1,r (q a.2))) (𝓝 ((0:ℝ),p)) (𝓝 (0:ℝ×Y)):=fstT.prodMk_nhds (rt.comp sndT)
  have ti:Tendsto (fun a:ℝ×E=>time a.1) (𝓝 ((0:ℝ),p)) (𝓝 0):=by
    simpa only [Function.comp_def,time0] using ((ct.tendsto 0).comp fstT)
  have setUp:Tendsto (fun a:ℝ×E=>((time a.1,r (q a.2)),(A.read (q a.2)).1)) (𝓝 ((0:ℝ),p)) (𝓝 (0:(ℝ×Y)×ℝ)):=
    (ti.prodMk_nhds (rt.comp sndT)).prodMk_nhds ((continuous_fst.tendsto (0:OriginalGeneratorTubeParameters)).comp raw)
  obtain ⟨_,frame⟩:=A.the_same_ordinary_source_and_target_parameter_room_read_the_full_original_stationary_transport_with_a_smooth_positive_real_clock_multiplier_from_its_identity_time_not_a_choice_of_orientation_of_the_observer
  obtain ⟨_,same,_,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  refine ⟨A,mk0.mono (fun _ u=>u.2.1),?_,O,N,i,oO,oN,n0,angle⟩
  filter_upwards [rin.eventually signed,setUp.eventually frame,sndT.eventually (oN.eventually_mem n0),
    raw.eventually A.native_face,q1.eventually A.event_inverse,sndT.eventually mk0] with a hit crop atN face back near
  let x:=a.2;let y:=r (q x);let v:=G (a.1,y)
  have zz:Z y=x:=(readHere x atN).2
  have go:v∈O:=hit.2.1
  have sp:(k (Z y)).1=(k (Z v)).1:=hit.2.2.1.trans hit.2.2.2.1.symm
  have rel:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k (Z y)).1,H.stationaryPhase a.1 (k (Z y)).2) (k (Z v)):=
    (same ((k (Z y)).1,H.stationaryPhase a.1 (k (Z y)).2) (k (Z v)) sp).mpr hit.2.2.2.2
  have pp:Z v=P a.1 x:=(what a.1 (Z y) (Z v)).mp rel |>.trans (congrArg (P a.1) zz)
  have recv:r (q (P a.1 x))=v:=by
    rw [←pp,show Z v=(i ⟨v,go⟩).val from written ⟨v,go⟩]
    exact angle ⟨v,go⟩
  have outside:(A.read (q x)).2.2=0:=face.2.1.mp (back.symm ▸ near.2.1.1)
  have writtenIn:A.toPhysical ((A.read (q x)).1,(y,0))=q x:=by
    have orig:((A.read (q x)).1,(y,(0:ℝ)))=A.read (q x):=Prod.ext rfl (Prod.ext rfl outside.symm)
    exact (congrArg A.toPhysical orig).trans back
  have read:=congrArg (fun d:OriginalGeneratorTubeParameters=>d.2.1) crop.2.2.2.1
  have rr:r (Q.flow.eval (time a.1) (A.toPhysical ((A.read (q x)).1,(y,0))))=v:=read
  rw [writtenIn,tm] at rr
  exact recv.trans rr.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.at_every_true_ordinary_mark_of_the_mixed_original_edge_the_unique_full_signed_action_reads_the_actual_four_dimensional_stationary_motion_in_its_own_receiving_screen
