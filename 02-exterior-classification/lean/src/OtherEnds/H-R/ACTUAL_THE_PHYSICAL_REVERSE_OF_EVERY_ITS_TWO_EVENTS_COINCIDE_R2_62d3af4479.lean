import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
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

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem the_same_genuine_past_null_curve_on_a_closed_parameter_interval_gives_an_actual_future_causal_piece_from_any_later_parameter_to_an_earlier_one_including_equal_physical_events
    (g:MetricField M)(V:(x:M)→TVec x)(c:ℝ→M) {a b:ℝ} (ha:0≤a) (ab:a<b)(hb:b≤1)
    (ct:ContinuousOn c (Icc (0:ℝ) 1)) (vel:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (-(velocity c t))):
    CausalPiece g V (c b) (c a):=by
  let σ:=positiveAffineCut b a
  have co:Continuous σ:=by unfold σ positiveAffineCut;fun_prop
  have rev(t:ℝ):σ t=positiveAffineCut a b (1-t):=by dsimp [σ,positiveAffineCut];ring
  have closed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):σ t∈Icc (0:ℝ) 1:=by rw [rev];exact positiveAffineCut_mem_closed ha ab.le hb ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have opened(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):σ t∈Ioo (0:ℝ) 1:=by rw [rev];exact positiveAffineCut_mem_open ha ab hb ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨c ∘ σ,?_,?_,ct.comp co.continuousOn (fun t ht=>closed t ht),?_⟩
  · simp [σ,positiveAffineCut]
  · change c (b+(a-b)*1)=c a;exact congrArg c (by ring)
  · intro t ht
    obtain ⟨regular,rv⟩:=vel (σ t) (opened t ht)
    have ds:MDifferentiableAt RModel RModel σ t:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt b a t).differentiableAt
    refine ⟨regular.comp t ds,?_⟩
    change FutureCausal g V (c (σ t)) (velocity (c ∘ positiveAffineCut b a) t)
    rw [velocity_positiveAffineCut c b a t regular]
    have changeSign(v:TVec (c (σ t))):(a-b) • v=(b-a) • (-v):=by rw [smul_neg,←neg_smul,neg_sub]
    rw [changeSign]
    obtain ⟨g0,v0⟩:=rv
    have pos:=sub_pos.mpr ab
    constructor
    · simpa [map_smul,smul_eq_mul,mul_assoc] using mul_nonpos_of_nonneg_of_nonpos pos.le (mul_nonpos_of_nonneg_of_nonpos pos.le g0)
    · simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg pos v0
end
end EMClassification
#print axioms EMClassification.the_same_genuine_past_null_curve_on_a_closed_parameter_interval_gives_an_actual_future_causal_piece_from_any_later_parameter_to_an_earlier_one_including_equal_physical_events
