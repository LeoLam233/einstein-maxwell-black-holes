import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_OUTWARD_GENERATOR_WITH_POSITIVE_DERIVATIVE_OF_THE_SAME_CORNER_GAP_HAS_A_JOINT_LOCAL_FLOW_WHOSE_TIME_SIGN_IS_EXACTLY_THE_GAP_SIGN_AT_EVERY_ACTUAL_LIP_START_R2
import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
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

theorem a_smooth_outward_corner_flow_with_one_strict_signed_gap_has_a_unique_smooth_return_clock_and_actual_footpoint_and_its_segment_from_each_nearby_positive_side_event_stays_nonnegative
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q:E→ℝ) (P:E×ℝ→E) (X:E→E) (z:E) (d:ℝ) (dp:0<d) (q0:q z=0)
    (qc:ContDiffAt ℝ ∞ q z) (inc:0<fderiv ℝ q z (X z))
    (box:∀x∈ball z d,P (x,0)=x ∧
      (∀t∈Ioo (-d) d,ContDiffAt ℝ ∞ P (x,t) ∧ HasDerivAt (fun s:ℝ=>P (x,s)) (X (P (x,t))) t) ∧
      StrictMonoOn (fun t:ℝ=>q (P (x,t))) (Ioo (-d) d)):
    ∃T:E→ℝ,T z=0 ∧ ContDiffAt ℝ ∞ T z ∧ ContDiffAt ℝ ∞ (fun x=>P (x,T x)) z ∧
      (∀ᶠ a in 𝓝 (z,(0:ℝ)),q (P a)=0 ↔ a.2=T a.1) ∧
      ∀ᶠ x in 𝓝 z,q (P (x,T x))=0 ∧
        (∀s∈Ioo (-d) d,q (P (x,s))=0 ↔ s=T x) ∧
        (0≤q x→T x≤0 ∧ ∀s∈Icc (T x) 0,0≤q (P (x,s))):=by
  let F:=fun a:E×ℝ=>q (P a)
  let I:=Ioo (-d) d
  have dz:z∈ball z d:=mem_ball_self dp
  have zt:(0:ℝ)∈I:=⟨neg_lt_zero.mpr dp,dp⟩
  have pq:P (z,0)=z:=(box z dz).1
  have ps:ContDiffAt ℝ ∞ P (z,(0:ℝ)):=((box z dz).2.1 0 zt).1
  have qs:ContDiffAt ℝ ∞ q (P (z,0)):=by rw [pq];exact qc
  have fs:ContDiffAt ℝ ∞ F (z,(0:ℝ)):=qs.comp _ ps
  have z0:F (z,(0:ℝ))=0:=by change q (P (z,0))=0;rw [pq,q0]
  let l:=fun t:ℝ=>(z,t)
  have lj:HasDerivAt l ((0,1):E×ℝ) 0:=(hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id 0)
  have j:HasDerivAt (F ∘ l) (fderiv ℝ F (z,(0:ℝ)) (0,1)) 0:=(fs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 lj
  have truej:HasDerivAt (F ∘ l) (fderiv ℝ q (P (z,0)) (X (P (z,0)))) 0:=(qs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ((box z dz).2.1 0 zt).2
  have row:fderiv ℝ F (z,(0:ℝ)) (0,1)=fderiv ℝ q z (X z):=by simpa only [pq] using j.unique truej
  let S:Set (E×ℝ):={a|F a=0}
  have hS:∀ᶠ a in 𝓝 (z,(0:ℝ)),a∈S↔F a=0:=Filter.Eventually.of_forall (fun _=>Iff.rfl)
  obtain ⟨T,tz,ts,eq⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S z 0 F fs z0 (row.trans_gt inc).ne' hS
  have g:ContDiffAt ℝ ∞ (fun x:E=>(x,T x)) z:=contDiffAt_id.prodMk ts
  have gz:(z,T z)=(z,(0:ℝ)):=by rw [tz]
  have ps':ContDiffAt ℝ ∞ P (z,T z):=by rw [tz];exact ps
  have gt:Tendsto (fun x:E=>(x,T x)) (𝓝 z) (𝓝 (z,(0:ℝ))):=by simpa only [tz] using g.continuousAt.tendsto
  have tt:Tendsto T (𝓝 z) (𝓝 (0:ℝ)):=by simpa only [tz] using ts.continuousAt.tendsto
  have hits:∀ᶠ x in 𝓝 z,F (x,T x)=0:=(gt.eventually eq).mono (fun x b=>b.mpr rfl)
  refine ⟨T,tz,ts,ps'.comp z g,eq,?_⟩
  filter_upwards [ball_mem_nhds z dp,tt.eventually (isOpen_Ioo.mem_nhds zt),hits] with x hx tx hit
  let r:=fun s:ℝ=>q (P (x,s))
  have mono:StrictMonoOn r I:=(box x hx).2.2
  have h0:r 0=q x:=congrArg q (box x hx).1
  have hT:r (T x)=0:=hit
  refine ⟨hit,fun s hs=>⟨fun v=>mono.injOn hs tx (v.trans hT.symm),fun v=>v ▸ hT⟩,?_⟩
  intro nonneg
  have t0:T x≤0:=(mono.le_iff_le tx zt).mp (hT.trans_le (nonneg.trans_eq h0.symm))
  refine ⟨t0,?_⟩
  intro s hs
  have si:s∈I:=⟨tx.1.trans_le hs.1,hs.2.trans_lt zt.2⟩
  exact hT.symm.trans_le ((mono.monotoneOn tx si hs.1))
end
end EMClassification
#print axioms EMClassification.a_smooth_outward_corner_flow_with_one_strict_signed_gap_has_a_unique_smooth_return_clock_and_actual_footpoint_and_its_segment_from_each_nearby_positive_side_event_stays_nonnegative
