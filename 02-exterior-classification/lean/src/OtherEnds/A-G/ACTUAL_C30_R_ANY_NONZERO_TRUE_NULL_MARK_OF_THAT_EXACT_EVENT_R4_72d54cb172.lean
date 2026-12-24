import TOD6_OTHER_END_ACTUAL_C30R_THE_BARE_ORIGINAL_ORDINARY_HORIZON_PHASE_CLASS_IS_INHABITED_BY_A_REAL_HORIZON_ARC_AND_OWNS_A_UNIQUE_OBSERVER_NORMALIZED_PHYSICAL_GENERATOR_INDEPENDENT_OF_ANY_SMOOTH_TIME_DIRECTION_R5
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

namespace ClassificationInput
theorem the_node_at_any_native_time_of_a_nonzero_genuine_null_curve_lying_locally_in_the_original_horizon_has_the_actual_oriented_generator_mark_in_one_of_its_two_clock_directions
    (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M)(t:ℝ)
    (md:MDifferentiableAt RModel STModel c t)(stay:∀ᶠ s in 𝓝 t,c s∈H.HplusClosed)
    (nz:velocity c t≠0)(en:H.g (c t) (velocity c t) (velocity c t)=0):
    H.trueOrientedOrdinaryHorizonVelocity (c t) (velocity c t) ∨ H.trueOrientedOrdinaryHorizonVelocity (c t) (-(velocity c t)):=by
  let p:=c t;let k:=velocity c t;let C:=extChartAt STModel p
  have src:p∈C.source:=mem_extChartAt_source p
  have cm:MDifferentiableAt STModel STModel C p:=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [C,extChartAt_source] using src)
  have der:DifferentiableAt ℝ (C∘c) t:=mdifferentiableAt_iff_differentiableAt.mp (cm.comp t md)
  have one:fderiv ℝ (C∘c) t 1=chartForward p p k:=by rw [←mfderiv_eq_fderiv,mfderiv_comp t cm md];rfl
  have read:HasDerivAt (C∘c) (chartForward p p k) t:=one ▸ der.hasFDerivAt.hasDerivAt
  have notzero:H.g p k (H.timeDirection p)≠0:=fun h=>
    (not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz p k (H.timeDirection p) nz en.le h)) (H.timelike_direction p)
  have arc(d:ℝ)(sgn:H.g p (d • k) (H.timeDirection p)<0):H.trueOrientedOrdinaryHorizonVelocity p (d • k):=by
    let τ:=fun s:ℝ=>t+d*s
    have at0:τ 0=t:=by change t+d*0=t;rw [mul_zero,add_zero]
    have dt:HasDerivAt τ d (0:ℝ):=by
      have m:HasDerivAt (fun y:ℝ=>d*y) d 0:=by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul d
      exact m.const_add t
    have f:Tendsto τ (𝓝 0) (𝓝 t):=at0 ▸ dt.continuousAt.tendsto
    refine ⟨?_,sgn,c∘τ,congrArg c at0,(show ContinuousAt c (τ 0) from at0.symm ▸ md.continuousAt).comp (f:=τ) dt.continuousAt,f.eventually stay,?_⟩
    · rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,en];ring
    · change HasDerivAt ((C∘c)∘τ) (chartForward p p (d • k)) 0
      have a:HasDerivAt (C∘c) (chartForward p p k) (τ 0):=at0.symm ▸ read
      exact (a.scomp 0 dt).congr_deriv ((chartForward p p).map_smul d k).symm
  rcases lt_or_gt_of_ne notzero with neg|pos
  · left
    have nn:H.g p ((1:ℝ) • k) (H.timeDirection p)<0:=by rwa [one_smul]
    simpa only [one_smul] using arc 1 nn
  · right
    have nn:H.g p ((-1:ℝ) • k) (H.timeDirection p)<0:=by rwa [neg_one_smul,map_neg,neg_apply,neg_lt_zero]
    simpa only [neg_one_smul] using arc (-1) nn
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_node_at_any_native_time_of_a_nonzero_genuine_null_curve_lying_locally_in_the_original_horizon_has_the_actual_oriented_generator_mark_in_one_of_its_two_clock_directions
