import DOC_ACTUAL_NULL_ENERGY_CORE_R2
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

theorem ClassificationInput.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k W:TVec p)
    (wt:FutureTimelike H.g H.timeDirection p W) (ca:H.g p k k≤0) (seen:H.g p k W<0):
    FutureCausal H.g H.timeDirection p k:=by
  refine ⟨ca,?_⟩
  by_contra! wrong
  let V:=H.timeDirection p
  let a:=H.g p k V
  let b:= -(H.g p k W)
  have ap:0≤a:=wrong
  have bp:0<b:=neg_pos.mpr seen
  have hn:k≠0:=by
    intro e
    have v:=seen
    rw [e,map_zero] at v
    exact (lt_irrefl (0:ℝ)) v
  let U:=a • W+b • V
  have perp:H.g p k U=0:=by dsimp [U,a,b,V];simp only [map_add,map_smul,smul_eq_mul];ring
  have gU:=actualLorentz_causalPerp_nonnegative H.g H.lorentz p k U hn ca perp
  have sym:H.g p V W=H.g p W V:=by obtain ⟨L,f⟩:=H.lorentz p;rw [f V W,f W V];simp only [mul_comm]
  have val:H.g p U U=(a*a)*(H.g p W W)+(2*a*b)*(H.g p W V)+(b*b)*(H.g p V V):=by
    dsimp [U];simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym];ring
  have u:(a*a)*(H.g p W W)≤0:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ap ap) wt.1.le
  have v:(2*a*b)*(H.g p W V)≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) wt.2.le
  have w:(b*b)*(H.g p V V)<0:=mul_neg_of_pos_of_neg (mul_pos bp bp) (H.timelike_direction p)
  linarith only [gU,val,u,v,w]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction
