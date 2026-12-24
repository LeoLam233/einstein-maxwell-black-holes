import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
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

theorem a_real_symmetric_two_dimensional_screen_gram_form_with_its_three_entries_close_to_the_genuine_unit_screen_pays_one_uniform_positive_quadratic_bound_for_every_transverse_vector
    (a b d:ℝ) (ha:(3:ℝ)/4≤a) (hb:b∈Icc (-(1:ℝ)/4) (1/4)) (hd:(3:ℝ)/4≤d) (x y:ℝ):
    (x^2+y^2)/2≤a*x^2+2*b*x*y+d*y^2:=by
  have e1:=mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have e2:=mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  rcases le_total 0 (x*y) with hp|hm
  · have cross:=mul_le_mul_of_nonneg_right hb.1 hp
    nlinarith only [e1,e2,cross,sq_nonneg (x-y)]
  · have cross:=mul_le_mul_of_nonpos_right hb.2 hm
    nlinarith only [e1,e2,cross,sq_nonneg (x+y)]

theorem a_continuous_original_two_screen_metric_normalized_to_the_identity_at_its_physical_center_is_uniformly_positive_on_a_common_open_neighborhood_independently_of_the_tangent_vector
    {B:Type*} [TopologicalSpace B] (p:B) (a b d:B→ℝ)
    (ac:ContinuousAt a p) (bc:ContinuousAt b p) (dc:ContinuousAt d p)
    (a0:a p=1) (b0:b p=0) (d0:d p=1):
    ∀ᶠ u in 𝓝 p,∀x y:ℝ,(x^2+y^2)/2≤a u*x^2+2*b u*x*y+d u*y^2:=by
  have e1:∀ᶠ u in 𝓝 p,(3:ℝ)/4<a u:=ac.eventually (isOpen_Ioi.mem_nhds (by change (3:ℝ)/4<a p;rw [a0];norm_num))
  have e2:∀ᶠ u in 𝓝 p,(3:ℝ)/4<d u:=dc.eventually (isOpen_Ioi.mem_nhds (by change (3:ℝ)/4<d p;rw [d0];norm_num))
  have e3:∀ᶠ u in 𝓝 p,b u∈Ioo (-(1:ℝ)/4) (1/4):=bc.eventually (isOpen_Ioo.mem_nhds (by rw [b0];constructor<;>norm_num))
  filter_upwards [e1,e2,e3] with u h1 h2 h3
  exact a_real_symmetric_two_dimensional_screen_gram_form_with_its_three_entries_close_to_the_genuine_unit_screen_pays_one_uniform_positive_quadratic_bound_for_every_transverse_vector
    _ _ _ h1.le (Ioo_subset_Icc_self h3) h2.le
end
end EMClassification
#print axioms EMClassification.a_continuous_original_two_screen_metric_normalized_to_the_identity_at_its_physical_center_is_uniformly_positive_on_a_common_open_neighborhood_independently_of_the_tangent_vector
