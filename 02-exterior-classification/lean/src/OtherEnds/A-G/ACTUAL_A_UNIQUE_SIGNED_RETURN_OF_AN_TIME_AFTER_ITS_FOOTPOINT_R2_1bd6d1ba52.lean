import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_OUTWARD_GENERATOR_WITH_POSITIVE_DERIVATIVE_OF_THE_SAME_CORNER_GAP_HAS_A_JOINT_LOCAL_FLOW_WHOSE_TIME_SIGN_IS_EXACTLY_THE_GAP_SIGN_AT_EVERY_ACTUAL_LIP_START_R2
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

theorem a_positive_start_for_an_actual_outgoing_flow_reaches_its_zero_foot_in_strict_negative_time_and_stays_inside_every_given_physical_gate_with_strict_gap_everywhere_after_its_foot
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z:E) (q:E→ℝ) (P:E×ℝ→E) (T:E→ℝ) (U:Set E) (openAt:U∈𝓝 z)
    (start:P (z,0)=z) (time:T z=0) (pc:ContinuousAt P (z,(0:ℝ))) (tc:ContinuousAt T z)
    (d:ℝ) (dp:0<d)
    (dynamics:∀ᶠ x in 𝓝 z,P (x,0)=x ∧ q (P (x,T x))=0 ∧
      StrictMonoOn (fun t:ℝ=>q (P (x,t))) (Ioo (-d) d)):
    ∀ᶠ x in 𝓝 z,0<q x→ T x<0 ∧
      (∀t∈Icc (T x) 0,P (x,t)∈U) ∧
      ∀t∈Ioc (T x) 0,0<q (P (x,t)):=by
  have pt:Tendsto P (𝓝 (z,(0:ℝ))) (𝓝 z):=by simpa only [start] using pc.tendsto
  have tt:Tendsto T (𝓝 z) (𝓝 (0:ℝ)):=time ▸ tc.tendsto
  obtain ⟨r,rp,g⟩:=Metric.nhds_basis_ball.mem_iff.mp (pt openAt)
  let a:=min d r
  have ap:0<a:=lt_min dp rp
  have L:(0:ℝ)∈Ioo (-a) a:=⟨neg_lt_zero.mpr ap,ap⟩
  have id0:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  filter_upwards [ball_mem_nhds z rp,tt.eventually (isOpen_Ioo.mem_nhds L),dynamics] with x hx w info
  intro qx
  have wd:T x∈Ioo (-d) d:=⟨(neg_le_neg (min_le_left d r)).trans_lt w.1,w.2.trans_le (min_le_left d r)⟩
  have zero:q (P (x,T x))=0:=info.2.1
  have top:0<q (P (x,0)):=by rw [info.1];exact qx
  have mono:=info.2.2
  have negT:T x<0:=(mono.lt_iff_lt wd id0).mp (zero.trans_lt top)
  refine ⟨negT,?_,?_⟩
  · intro t ht
    apply g
    change max (dist x z) (dist t 0)<r
    refine max_lt_iff.mpr ⟨hx,?_⟩
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact ⟨(neg_le_neg (min_le_right d r)).trans_lt (w.1.trans_le ht.1),ht.2.trans_lt rp⟩
  · intro t ht
    have wt:t∈Ioo (-d) d:=⟨wd.1.trans ht.1,ht.2.trans_lt dp⟩
    exact zero.symm.trans_lt (mono wd wt ht.1)
end
end EMClassification
#print axioms EMClassification.a_positive_start_for_an_actual_outgoing_flow_reaches_its_zero_foot_in_strict_negative_time_and_stays_inside_every_given_physical_gate_with_strict_gap_everywhere_after_its_foot
