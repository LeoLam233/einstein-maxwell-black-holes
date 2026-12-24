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

theorem OriginalNormalizedSmoothNullLeafRoom.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p):
    let E:=ℝ×ℝ
    let P:=fun t:ℝ=>fun y:E=>(A.read (H.flow.eval t (A.toPhysical (0,(y,0))))).2.1
    (∀ᶠ b in 𝓝 (0:ℝ×E),ContDiffAt ℝ ∞ (fun v:ℝ×E=>P v.1 v.2) b) ∧
    (∀ᶠ y in 𝓝 (0:E),P 0 y=y) ∧
    (∀ᶠ w in 𝓝 (0:(ℝ×E)×ℝ),P w.2 (P w.1.1 w.1.2)=P (w.2+w.1.1) w.1.2) ∧
    ∀ᶠ b in 𝓝 (0:ℝ×E),P (-b.1) (P b.1 b.2)=b.2:=by
  intro E P
  obtain ⟨sc,r,rp,ind⟩:=A.the_same_actual_stationary_motion_in_arbitrary_ordinary_rooms_has_one_jointly_smooth_angular_readout_on_a_uniform_box_independent_of_all_true_source_generator_times A 0 (H.flow.zero p)
  simp only [zero_add] at sc ind
  let I:=fun y:E=>(show OriginalGeneratorTubeParameters from (0,(y,0)))
  have ic:Continuous I:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have it:Tendsto I (𝓝 (0:E)) (𝓝 0):=ic.tendsto _
  have id:∀ᶠ y in 𝓝 (0:E),P 0 y=y:=by
    filter_upwards [it.eventually A.native_face] with y h
    change (A.read (H.flow.eval 0 (A.toPhysical (I y)))).2.1=y
    rw [H.flow.zero,h.1]
  let X:=(ℝ×E)×ℝ
  let J:=fun w:X=>I w.1.2
  let Z:=fun w:X=>H.flow.eval w.1.1 (A.toPhysical (J w))
  let β:=fun w:X=>A.read (Z w)
  have jc:Continuous J:=ic.comp continuous_fst.snd
  have jt:Tendsto J (𝓝 (0:X)) (𝓝 0):=jc.tendsto _
  have ft:ContinuousAt (fun w:X=>A.toPhysical (J w)) 0:=A.to_regular.continuousAt.tendsto.comp jt
  have tc:ContinuousAt (fun w:X=>(w.1.1,A.toPhysical (J w))) 0:=continuous_fst.fst.continuousAt.prodMk ft
  have zc:ContinuousAt Z (0:X):=(show Continuous (fun w:ℝ×M=>H.flow.eval w.1 w.2) from H.flow_smooth.continuous).continuousAt.tendsto.comp tc.tendsto
  have z0:Z (0:X)=p:=by change H.flow.eval 0 (A.toPhysical 0)=p;rw [H.flow.zero,A.to_zero]
  have zt:Tendsto Z (𝓝 (0:X)) (𝓝 p):=by simpa only [z0] using zc.tendsto
  have bt:Tendsto β (𝓝 (0:X)) (𝓝 0):=by
    have h:Tendsto β (𝓝 (0:X)) (𝓝 (A.read p)):=A.read_regular.continuousAt.tendsto.comp zt
    rw [A.read_center] at h;exact h
  have atOrd:Tendsto (fun w:X=>(w.2,(β w).2.1)) (𝓝 0) (𝓝 (0:ℝ×E)):=(continuous_snd.tendsto (0:X)).prodMk_nhds ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp bt)
  have atTime:Tendsto (fun w:X=>(β w).1) (𝓝 0) (𝓝 (0:ℝ)):=continuous_fst.continuousAt.tendsto.comp bt
  have law:∀ᶠ w in 𝓝 (0:X),P w.2 (P w.1.1 w.1.2)=P (w.2+w.1.1) w.1.2:=by
    filter_upwards [jt.eventually A.native_face,zt.eventually A.event_inverse,bt.eventually A.native_face,
      atOrd.eventually (ball_mem_nhds _ rp),atTime.eventually (Ioo_mem_nhds (neg_lt_zero.mpr rp) rp)] with w initial restore face inBox clock
    have seen:Z w∈H.HplusClosed:=H.actual_Hplus_closed_stationary w.1.1 (initial.2.1.mpr rfl)
    have back:A.toPhysical (β w)=Z w:=restore
    have no:(β w).2.2=0:=face.2.1.mp (back.symm ▸ seen)
    have spec:((β w).1,((β w).2.1,(0:ℝ)))=β w:=Prod.ext rfl (Prod.ext rfl no.symm)
    have eq:(A.read (H.flow.eval w.2 (A.toPhysical ((β w).1,((β w).2.1,0))))).2.1=P w.2 (β w).2.1:=
      ind (w.2,(β w).2.1) inBox (β w).1 clock
    rw [spec,back] at eq
    calc
      P w.2 (P w.1.1 w.1.2)=(A.read (H.flow.eval w.2 (Z w))).2.1:=eq.symm
      _=P (w.2+w.1.1) w.1.2:=by change (A.read (H.flow.eval w.2 (H.flow.eval w.1.1 (A.toPhysical (J w))))).2.1=_;rw [←H.flow.add]
  have negpair:Continuous (fun b:ℝ×E=>(b,-b.1)):=continuous_id.prodMk continuous_fst.neg
  have n0:((0:ℝ×E),-((0:ℝ×E).1))=(0:X):=by change ((0:ℝ×E),-(0:ℝ))=0;rw [neg_zero];rfl
  have nt:Tendsto (fun b:ℝ×E=>(b,-b.1)) (𝓝 0) (𝓝 (0:X)):=by simpa only [n0] using negpair.tendsto (0:ℝ×E)
  refine ⟨sc,id,law,?_⟩
  filter_upwards [nt.eventually law,(continuous_snd.tendsto (0:ℝ×E)).eventually id] with b h base
  have e:P (-b.1) (P b.1 b.2)=P (-b.1+b.1) b.2:=h
  rw [neg_add_cancel] at e;exact e.trans base
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
