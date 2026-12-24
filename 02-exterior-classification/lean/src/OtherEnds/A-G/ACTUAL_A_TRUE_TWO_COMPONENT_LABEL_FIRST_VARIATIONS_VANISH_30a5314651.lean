import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3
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

theorem an_original_continuous_two_component_reading_with_zero_differential_only_on_the_open_segment_is_constant_also_at_both_endpoints
    (F:ℝ→ℝ×ℝ) (a b:ℝ) (ab:a≤b)
    (cont:ContinuousOn F (Icc a b)) (jet:∀t∈Ioo a b,HasDerivAt F 0 t):F b=F a:=by
  have inc (f:ℝ→ℝ)(hc:ContinuousOn f (Icc a b))(hd:∀t∈Ioo a b,HasDerivAt f 0 t):f a≤f b:=by
    have mono:MonotoneOn f (Icc a b):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t ht).deriv.ge
    exact mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  have eq (f:ℝ→ℝ)(hc:ContinuousOn f (Icc a b))(hd:∀t∈Ioo a b,HasDerivAt f 0 t):f b=f a:=by
    have d:∀t∈Ioo a b,HasDerivAt (-f) 0 t:=fun t ht=>by simpa only [neg_zero] using (hd t ht).neg
    exact le_antisymm (neg_le_neg_iff.mp (inc (-f) hc.neg d)) (inc f hc hd)
  have row (L:(ℝ×ℝ)→L[ℝ]ℝ):L (F b)=L (F a):=by
    apply eq (L ∘ F) (L.continuous.comp_continuousOn cont)
    intro t ht
    simpa only [map_zero] using L.hasFDerivAt.comp_hasDerivAt t (jet t ht)
  exact Prod.ext (row (ContinuousLinearMap.fst ℝ _ _)) (row (ContinuousLinearMap.snd ℝ _ _))
end
end EMClassification
#print axioms EMClassification.an_original_continuous_two_component_reading_with_zero_differential_only_on_the_open_segment_is_constant_also_at_both_endpoints
