import TOD6_OTHER_END_ACTUAL_THE_TRUE_STATIONARY_ISOMETRY_BETWEEN_ANY_TWO_ORDINARY_NULL_FOLIATION_ROOMS_HAS_ITS_OWN_C2_TRANSVERSE_TWO_LABEL_TRANSITION_INDEPENDENT_OF_GENERATOR_TIME_ON_A_COMMON_BOX_R5
import TOD6_OTHER_END_ACTUAL_IN_EVERY_GENUINE_NORMALIZED_ORDINARY_HORIZON_ROOM_THE_FULL_ORIGINAL_PHYSICAL_METRIC_OF_ITS_ACTUAL_SWEEP_IS_THE_METRIC_OF_THE_SAME_ZERO_TIME_SCREEN_AFTER_DISCARDING_BOTH_NATIVE_TIME_COMPONENTS_R3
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

theorem OriginalNormalizedSmoothNullLeafRoom.in_a_single_actual_open_source_room_independent_of_all_receiving_charts_every_nearby_stationary_time_takes_a_full_original_common_generator_slab_into_one_receiving_generator_label
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let D:=(ℝ×(ℝ×ℝ));let J:=A.actualTimeAngleSweep
    ∀ᶠ c:D in 𝓝 0,∀{q:M}(B:OriginalNormalizedSmoothNullLeafRoom H q)(s₀:ℝ),H.flow.eval s₀ (J c)∈B.domain→
      ∃r>0,∀s∈ball s₀ r,∀y∈ball c.2 r,∀t∈Ioo (c.1-r) (c.1+r),
        (B.read (H.flow.eval s (J (t,y)))).2.1=(B.read (H.flow.eval s (J (c.1,y)))).2.1:=by
  intro D J
  let L:=fun v:D=>(v.1,(v.2,(0:ℝ)))
  have ls:ContDiff ℝ ∞ L:=contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have lt:Tendsto L (𝓝 0) (𝓝 0):=ls.continuous.continuousAt.tendsto
  have base:=A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord
  filter_upwards [base,eventually_eventually_nhds.mpr (lt.eventually A.native_face)] with c reg leaves
  intro q B s₀ member
  let G:=fun w:ℝ×D=>H.flow.eval w.1 (J w.2)
  have now:ContinuousAt J c:=reg.1.continuousAt
  have left:ContinuousAt (fun w:ℝ×D=>w.1) (s₀,c):=continuousAt_fst
  have outerT:Tendsto J (𝓝 c) (𝓝 (J c)):=now.tendsto
  have innerT:Tendsto (Prod.snd:ℝ×D→D) (𝓝 (s₀,c)) (𝓝 c):=continuous_snd.tendsto (s₀,c)
  have compT:=Filter.Tendsto.comp outerT innerT
  have right:ContinuousAt (fun w:ℝ×D=>J w.2) (s₀,c):=compT
  have bothAt:ContinuousAt (fun w:ℝ×D=>(w.1,J w.2)) (s₀,c):=left.prodMk right
  have cont:ContinuousAt G (s₀,c):=H.flow_smooth.continuous.continuousAt.comp bothAt
  have target:∀ᶠ w:ℝ×D in 𝓝 (s₀,c),G w∈B.domain:=cont.preimage_mem_nhds (B.open_domain.mem_nhds member)
  have both:=target.and ((continuous_snd.tendsto (s₀,c)).eventually leaves)
  obtain ⟨r,hr,slab⟩:=Metric.nhds_basis_ball.mem_iff.mp both
  refine ⟨r,hr,?_⟩
  intro s hs y hy t ht
  let line:=fun a:ℝ=>J (a,y)
  let c₁:=H.flow.eval s ∘ line
  have data(a:ℝ)(h:a∈Ioo (c.1-r) (c.1+r)):c₁ a∈B.domain ∧ c₁ a∈H.HplusClosed ∧
      MDifferentiableAt RModel STModel c₁ a ∧ H.g (c₁ a) (velocity c₁ a) (velocity c₁ a)=0:=by
    have d:dist a c.1<r:=by rw [Real.dist_eq,abs_lt];exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have box:(s,(a,y))∈ball (s₀,c) r:=max_lt_iff.mpr ⟨hs,max_lt_iff.mpr ⟨d,hy⟩⟩
    obtain ⟨inside,_,sheet,native⟩:=slab box
    obtain ⟨df,_,null⟩:=native rfl
    have md:MDifferentiableAt STModel STModel (H.flow.eval s) (line a):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
    have moved:velocity c₁ a=mfderiv STModel STModel (H.flow.eval s) (line a) (velocity line a):=by unfold velocity;rw [mfderiv_comp a md df];rfl
    refine ⟨inside,H.actual_Hplus_closed_stationary s (sheet.mpr rfl),md.comp a df,?_⟩
    rw [moved];exact ((H.metric_stationary s).2 (line a) (velocity line a) (velocity line a)).symm.trans null
  have step(a b:ℝ)(ae:a∈Ioo (c.1-r) (c.1+r))(be:b∈Ioo (c.1-r) (c.1+r))(le:a≤b):(B.read (c₁ b)).2.1=(B.read (c₁ a)).2.1:=by
    have inc(a₁:ℝ)(k:a₁∈Icc a b):a₁∈Ioo (c.1-r) (c.1+r):=⟨ae.1.trans_le k.1,k.2.trans_lt be.2⟩
    apply B.angular_constant a b le c₁
    · exact fun z hz=>(data z (inc z hz)).2.2.1.continuousAt.continuousWithinAt
    · exact fun z hz=>(data z (inc z hz)).1
    · exact fun z hz=>(data z (inc z hz)).2.1
    · exact fun z hz=>(data z (inc z (Ioo_subset_Icc_self hz))).2.2
  have center:c.1∈Ioo (c.1-r) (c.1+r):=⟨by linarith,by linarith⟩
  rcases le_total c.1 t with h|h
  · exact step c.1 t center ht h
  · exact (step t c.1 ht center h).symm
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.in_a_single_actual_open_source_room_independent_of_all_receiving_charts_every_nearby_stationary_time_takes_a_full_original_common_generator_slab_into_one_receiving_generator_label
