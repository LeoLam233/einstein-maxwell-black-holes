import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_MOTION_OF_AN_ARBITRARY_CONTINUOUS_FINITE_SECTION_WITH_ITS_TRUE_INVERSE_ANGULAR_RELABEL_HAS_ZERO_TRANSVERSE_DRIFT_IN_THE_ORIGINAL_ORDINARY_BOX_R3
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_same_ordinary_source_and_target_parameter_room_read_the_full_original_stationary_transport_with_a_smooth_positive_real_clock_multiplier_from_its_identity_time_not_a_choice_of_orientation_of_the_observer
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p):
    let E:=ℝ×(ℝ×ℝ);let D:=E×ℝ;let I:=fun z:D=>(z.2,(z.1.2,(0:ℝ)))
    let Q:=fun z:D=>H.flow.eval z.1.1 (A.toPhysical (I z))
    let Ξ:=A.read ∘ Q;let h:=fun z:D=>(Ξ z).1
    let P:=fun z:E=>(A.read (H.flow.eval z.1 (A.toPhysical (0,(z.2,0))))).2.1
    let speedFn:=fun z:D=>fderiv ℝ h z ((0:E),1)
    speedFn 0=1 ∧ ∀ᶠ z in 𝓝 (0:D),ContDiffAt ℝ ∞ Ξ z ∧ ContDiffAt ℝ ∞ speedFn z ∧ 0<speedFn z ∧
       Ξ z=(h z,(P z.1,0)) ∧ A.toPhysical (Ξ z)=Q z:=by
  intro E D I Q Ξ h P speedFn
  have iS:ContDiff ℝ ∞ I:=contDiff_snd.prodMk (contDiff_fst.snd.prodMk contDiff_const)
  have I0:I 0=0:=rfl
  have it:Tendsto I (𝓝 (0:D)) (𝓝 0):=I0 ▸ iS.continuous.continuousAt.tendsto
  have Q0:Q 0=p:=by change H.flow.eval 0 (A.toPhysical (I 0))=p;rw [I0,A.to_zero,H.flow.zero]
  have qs:∀ᶠ z in 𝓝 (0:D),ContMDiffAt 𝓘(ℝ,D) STModel ∞ Q z:=by
    filter_upwards [it.eventually A.smooth_to] with z u
    have t:ContMDiffAt 𝓘(ℝ,D) RModel ∞ (fun z:D=>z.1.1) z:=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.fst.contDiffAt
    exact H.flow_smooth.contMDiffAt.comp z (t.prodMk (u.comp z (contMDiffAt_iff_contDiffAt.mpr iS.contDiffAt)))
  have qt:Tendsto Q (𝓝 0) (𝓝 p):=Q0 ▸ qs.self_of_nhds.continuousAt.tendsto
  have smooth:∀ᶠ z in 𝓝 (0:D),ContDiffAt ℝ ∞ Ξ z:=by
    filter_upwards [qs,qt.eventually A.smooth_read] with z fg rd
    exact contMDiffAt_iff_contDiffAt.mp (rd.comp z fg)
  have speed:∀ᶠ z in 𝓝 (0:D),ContDiffAt ℝ ∞ speedFn z:=by
    filter_upwards [smooth] with z f
    exact (f.fst.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have axis:Tendsto (fun t:ℝ=>((0:E),t)) (𝓝 0) (𝓝 (0:D)):=tendsto_const_nhds.prodMk_nhds (tendsto_id (α:=ℝ))
  have at0:(fun t:ℝ=>h ((0:E),t))=ᶠ[𝓝 0] id:=by
    filter_upwards [axis.eventually (it.eventually A.native_face)] with t f
    change (A.read (H.flow.eval 0 (A.toPhysical (t,((0:ℝ×ℝ),(0:ℝ)))))).1=t
    rw [H.flow.zero]
    exact congrArg Prod.fst f.1
  have dh:HasDerivAt (fun t:ℝ=>h ((0:E),t)) (speedFn 0) 0:=
    smooth.self_of_nhds.fst.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) (0:E)).prodMk (hasDerivAt_id' 0))
  have z0:speedFn 0=1:=(dh.congr_of_eventuallyEq at0.symm).unique (hasDerivAt_id' 0)
  have pos:∀ᶠ z in 𝓝 (0:D),0<speedFn z:=speed.self_of_nhds.continuousAt.tendsto.eventually (Ioi_mem_nhds (z0.symm ▸ zero_lt_one))
  have rt:Tendsto Ξ (𝓝 (0:D)) (𝓝 (0:OriginalGeneratorTubeParameters)):=by
    have e:Ξ 0=0:=by change A.read (Q 0)=0;rw [Q0,A.read_center]
    exact e ▸ smooth.self_of_nhds.continuousAt.tendsto
  obtain ⟨_,r,rp,ang⟩:=A.the_same_actual_stationary_motion_in_arbitrary_ordinary_rooms_has_one_jointly_smooth_angular_readout_on_a_uniform_box_independent_of_all_true_source_generator_times A 0 (H.flow.zero p)
  simp only [zero_add] at ang
  have fst:Tendsto (fun z:D=>z.1) (𝓝 (0:D)) (𝓝 (0:E)):=continuous_fst.tendsto _
  have snd:Tendsto (fun z:D=>z.2) (𝓝 (0:D)) (𝓝 (0:ℝ)):=continuous_snd.tendsto _
  refine ⟨z0,?_⟩
  filter_upwards [smooth,speed,pos,it.eventually A.native_face,qt.eventually A.event_inverse,rt.eventually A.native_face,
    fst.eventually (ball_mem_nhds _ rp),snd.eventually (Ioo_mem_nhds (neg_lt_zero.mpr rp) rp)] with z sm ds positive src back tgt zr zt
  have inside:Q z∈H.HplusClosed:=H.actual_Hplus_closed_stationary z.1.1 (src.2.1.mpr rfl)
  have v:(Ξ z).2.2=0:=tgt.2.1.mp (back.symm ▸ inside)
  exact ⟨sm,ds,positive,Prod.ext rfl (Prod.ext (ang z.1 zr z.2 zt) v),back⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_same_ordinary_source_and_target_parameter_room_read_the_full_original_stationary_transport_with_a_smooth_positive_real_clock_multiplier_from_its_identity_time_not_a_choice_of_orientation_of_the_observer
