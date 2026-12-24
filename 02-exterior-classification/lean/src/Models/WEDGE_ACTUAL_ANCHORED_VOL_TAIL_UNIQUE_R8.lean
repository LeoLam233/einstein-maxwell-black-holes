import TOD2_WEDGE_ACTUAL_ANCHORED_PHASE_SCALED_PATH_R5
import GEODESIC_ACTUAL_PATH_OPERATORS_R4

/-! Uniqueness for the anchored comparison is a small
actual displacement problem. The two paths may have been
constructed differently; a single same-box pointwise
Lipschitz price for their source difference is sufficient. -/
namespace EMClassification
open Set Filter Function GeodesicPath
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4690
set_option maxHeartbeats 3800000

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem norm_actual_wedge_same_anchored_integral_path_unique
    (T K:ℝ) (hT:0≤T) (k0:0≤K) (small:T*K<1)
    (u v w: C(TimeBox T,V))
    (E:u-v=pathPrimitiveCLM T hT w)
    (price:∀t:TimeBox T,‖w t‖≤K*‖u t-v t‖) :
    u=v := by
  have H : ‖w‖≤K*‖u-v‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg k0 (norm_nonneg _))).mpr
    intro t
    exact (price t).trans (mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm (u-v) t) k0)
  have P : ‖u-v‖≤T*(K*‖u-v‖) := by
    calc
      _=‖pathPrimitiveCLM T hT w‖ := congrArg norm E
      _≤‖pathPrimitiveCLM (E:=V) T hT‖*‖w‖ := (pathPrimitiveCLM (E:=V) T hT).le_opNorm w
      _≤_ := mul_le_mul (pathPrimitiveCLM_norm_le (E:=V) T hT) H (norm_nonneg w) hT
  have A : u-v=0 := by
    apply norm_eq_zero.mp
    by_contra! h
    have pos : 0<‖u-v‖ := lt_of_le_of_ne (norm_nonneg _) h.symm
    have no := mul_lt_mul_of_pos_right small pos
    nlinarith only [P,no]
  exact sub_eq_zero.mp A

omit [CompleteSpace V] in
theorem norm_actual_wedge_endpoint_is_C2_from_actual_fixed_box
    (T:ℝ) (hT:0<T) {U:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S:U→C(TimeBox T,V)) (p:U) (C:ContDiffAt ℝ 2 S p) :
    let t : TimeBox T := ⟨T,⟨by linarith only [hT],le_rfl⟩⟩
    ContDiffAt ℝ 2 (fun y=>S y t) p := by
  intro t
  exact (evaluatePathCLM (E:=V) t).contDiff.contDiffAt.comp p C

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_same_anchored_integral_path_unique
#print axioms EMClassification.norm_actual_wedge_endpoint_is_C2_from_actual_fixed_box
