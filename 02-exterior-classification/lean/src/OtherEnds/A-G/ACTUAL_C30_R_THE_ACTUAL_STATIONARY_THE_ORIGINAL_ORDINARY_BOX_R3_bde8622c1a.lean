import TOD6_OTHER_END_ACTUAL_THE_JOINT_NATIVE_MOTION_OF_ORIGINAL_ORDINARY_HORIZON_GENERATOR_LABELS_OBEYS_THE_TRUE_LOCAL_KILLING_GROUP_LAW_SIMULTANEOUSLY_IN_BOTH_TIME_PARAMETERS_AND_IN_THE_LABEL_WITHOUT_AN_INVARIANT_SECTION
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_KILLING_MOTION_OF_EVERY_REAL_ORDINARY_SECTION_READS_ONE_JOINTLY_SMOOTH_TWO_ANGLE_IN_ANY_TARGET_ROOM_INDEPENDENT_OF_ITS_SOURCE_CLOCK_ON_A_SINGLE_UNIFORM_THREE_PARAMETER_BOX_R2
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

theorem OriginalNormalizedSmoothNullLeafRoom.countertranslation_of_the_actual_native_section_by_its_own_true_inverse_angular_flow_recovers_the_same_screen_label_at_all_nearby_times_and_all_nearby_original_labels
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p)
    (h:(ℝ×ℝ)→ℝ) (h0:h 0=0) (hc:ContinuousAt h 0):
    let P:=fun b:ℝ×(ℝ×ℝ)=>(A.read (H.flow.eval b.1 (A.toPhysical (0,(b.2,0))))).2.1
    let Q:=fun y:ℝ×ℝ=>A.toPhysical (h y,(y,0))
    let F:=fun b:ℝ×(ℝ×ℝ)=>H.flow.eval b.1 (Q (P (-b.1,b.2)))
    F 0=p ∧ Tendsto F (𝓝 0) (𝓝 p) ∧
      ∀ᶠ b in 𝓝 (0:ℝ×(ℝ×ℝ)),F b∈H.HplusClosed ∧
        A.read (F b)=((A.read (F b)).1,(b.2,0)) ∧
        A.toPhysical ((A.read (F b)).1,(b.2,0))=F b:=by
  intro P Q F
  let E:=ℝ×ℝ
  let D:=ℝ×E
  obtain ⟨smooth,identity,_,inverse⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have id:P 0=0:=identity.self_of_nhds
  let B:=fun w:D=>(-w.1,w.2)
  have b0:B 0=0:=by change (-0,(0:E))=0;rw [neg_zero];rfl
  have bt:Tendsto B (𝓝 0) (𝓝 0):=by
    have C:Continuous B:=continuous_fst.neg.prodMk continuous_snd
    simpa only [b0] using C.tendsto 0
  have pt:Tendsto P (𝓝 (0:D)) (𝓝 0):=by
    have c:ContinuousAt P (0:D):=smooth.self_of_nhds.continuousAt
    simpa only [id] using c.tendsto
  let Y:=P ∘ B
  have yt:Tendsto Y (𝓝 0) (𝓝 0):=pt.comp bt
  let J:=fun w:D=>(h (Y w),(Y w,(0:ℝ)))
  have htime:Tendsto (fun w:D=>h (Y w)) (𝓝 0) (𝓝 0):=by
    have q:Tendsto h (𝓝 0) (𝓝 (0:ℝ)):=h0 ▸ hc.tendsto
    exact q.comp yt
  have jt:Tendsto J (𝓝 0) (𝓝 (0:OriginalGeneratorTubeParameters)):=
    htime.prodMk_nhds (yt.prodMk_nhds tendsto_const_nhds)
  have J0:J 0=0:=by change (h (P (B 0)),(P (B 0),(0:ℝ)))=0;rw [b0,id,h0];rfl
  have f0:F 0=p:=by
    change H.flow.eval 0 (A.toPhysical (J 0))=p
    rw [J0,A.to_zero,H.flow.zero]
  have toP:Tendsto (fun w:D=>A.toPhysical (J w)) (𝓝 0) (𝓝 p):=by
    have h':Tendsto A.toPhysical (𝓝 (0:OriginalGeneratorTubeParameters)) (𝓝 p):=by
      have a:ContinuousAt A.toPhysical (0:OriginalGeneratorTubeParameters):=A.to_regular.continuousAt
      simpa only [A.to_zero] using a.tendsto
    exact h'.comp jt
  have ft:Tendsto F (𝓝 0) (𝓝 p):=by
    have lift:Tendsto (fun w:D=>(w.1,A.toPhysical (J w))) (𝓝 0) (𝓝 ((0:ℝ),p)):=(continuous_fst.tendsto (0:D)).prodMk_nhds toP
    have g:Continuous (fun w:ℝ×M=>H.flow.eval w.1 w.2):=H.flow_smooth.continuous
    have gt:Tendsto (fun w:ℝ×M=>H.flow.eval w.1 w.2) (𝓝 ((0:ℝ),p)) (𝓝 p):=by simpa only [H.flow.zero] using g.tendsto ((0:ℝ),p)
    change Tendsto ((fun w:ℝ×M=>H.flow.eval w.1 w.2) ∘ (fun w:D=>(w.1,A.toPhysical (J w)))) (𝓝 (0:D)) (𝓝 p)
    exact gt.comp lift
  have rt:Tendsto (A.read ∘ F) (𝓝 0) (𝓝 0):=by
    have r:Tendsto A.read (𝓝 p) (𝓝 0):=A.read_center ▸ A.read_regular.continuousAt.tendsto
    exact r.comp ft
  obtain ⟨_,r,rp,clock⟩:=A.the_same_actual_stationary_motion_in_arbitrary_ordinary_rooms_has_one_jointly_smooth_angular_readout_on_a_uniform_box_independent_of_all_true_source_generator_times A 0 (H.flow.zero p)
  simp only [zero_add] at clock
  have lab:Tendsto (fun w:D=>(w.1,Y w)) (𝓝 0) (𝓝 (0:D)):=(continuous_fst.tendsto (0:D)).prodMk_nhds yt
  refine ⟨f0,ft,?_⟩
  filter_upwards [bt.eventually inverse,jt.eventually A.native_face,ft.eventually A.event_inverse,rt.eventually A.native_face,lab.eventually (ball_mem_nhds _ rp),htime.eventually (Ioo_mem_nhds (neg_lt_zero.mpr rp) rp)] with w cancel face back target wl wt
  have orig:A.toPhysical (J w)∈H.HplusClosed:=face.2.1.mpr rfl
  have stationary:F w∈H.HplusClosed:=H.actual_Hplus_closed_stationary w.1 orig
  have ang:(A.read (F w)).2.1=w.2:=by
    have ch:(A.read (F w)).2.1=P (w.1,Y w):=clock (w.1,Y w) wl (h (Y w)) wt
    have cb:P (-(-w.1),P (-w.1,w.2))=w.2:=cancel
    rw [neg_neg] at cb
    exact ch.trans cb
  have tr:(A.read (F w)).2.2=0:=target.2.1.mp (back.symm ▸ stationary)
  have e:A.read (F w)=((A.read (F w)).1,(w.2,0)):=Prod.ext rfl (Prod.ext ang tr)
  exact ⟨stationary,e,(congrArg A.toPhysical e).symm.trans back⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.countertranslation_of_the_actual_native_section_by_its_own_true_inverse_angular_flow_recovers_the_same_screen_label_at_all_nearby_times_and_all_nearby_original_labels
