import TOD6_OTHER_END_ACTUAL_A_NORMALIZED_TWO_DIMENSIONAL_PHYSICAL_SCREEN_GRAM_FORM_KEEPS_A_UNIFORM_LOWER_BOUND_ON_A_SINGLE_TRUE_NATIVE_LABEL_ROOM_FOR_ALL_TRANSVERSE_VECTORS
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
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

theorem a_genuinely_normalized_native_two_screen_in_a_true_local_foliation_has_one_uniform_metric_lower_bound_simultaneously_for_all_transverse_vectors
    (G:Cov2) (j:ℝ×(ℝ×ℝ)→SpaceTimeModel)
    (hg:MetricJetAt G (j 0)) (j2:ContDiffAt ℝ (1+1) j 0)
    (sym:∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),∀v w,chartB G (j q) v w=chartB G (j q) w v)
    (center:∀v w:ℝ×ℝ,immersionMetric G j 0 (0,v) (0,w)=v.1*w.1+v.2*w.2):
    ∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),∀v:ℝ×ℝ,(v.1^2+v.2^2)/2≤ immersionMetric G j q (0,v) (0,v):=by
  let e1:ℝ×(ℝ×ℝ):=(0,(1,0))
  let e2:ℝ×(ℝ×ℝ):=(0,(0,1))
  let a:=fun q=>immersionMetric G j q e1 e1
  let b:=fun q=>immersionMetric G j q e1 e2
  let d:=fun q=>immersionMetric G j q e2 e2
  have a0:a 0=1:=by change immersionMetric G j 0 (0,((1,0):ℝ×ℝ)) (0,(1,0))=1; rw [center];norm_num
  have b0:b 0=0:=by change immersionMetric G j 0 (0,((1,0):ℝ×ℝ)) (0,(0,1))=0; rw [center];norm_num
  have d0:d 0=1:=by change immersionMetric G j 0 (0,((0,1):ℝ×ℝ)) (0,(0,1))=1; rw [center];norm_num
  have lower:=a_continuous_original_two_screen_metric_normalized_to_the_identity_at_its_physical_center_is_uniformly_positive_on_a_common_open_neighborhood_independently_of_the_tangent_vector
    0 a b d (immersionMetric_diff hg j2 e1 e1).continuousAt (immersionMetric_diff hg j2 e1 e2).continuousAt (immersionMetric_diff hg j2 e2 e2).continuousAt a0 b0 d0
  filter_upwards [lower,sym] with q h ss
  intro v
  have split:((0,v):ℝ×(ℝ×ℝ))=v.1 • e1+v.2 • e2:=by
    rcases v with ⟨i,k⟩
    apply Prod.ext
    · change (0:ℝ)=i*0+k*0;ring
    · apply Prod.ext
      · change i=i*1+k*0;ring
      · change k=i*0+k*1;ring
  let L:=fderiv ℝ j q
  let B:=chartB G (j q)
  have form:immersionMetric G j q (0,v) (0,v)=a q*v.1^2+2*b q*v.1*v.2+d q*v.2^2:=by
    change B (L (0,v)) (L (0,v))=B (L e1) (L e1)*v.1^2+2*B (L e1) (L e2)*v.1*v.2+B (L e2) (L e2)*v.2^2
    rw [split]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    rw [show B (L e2) (L e1)=B (L e1) (L e2) from ss _ _]
    ring
  exact form.symm ▸ h v.1 v.2
end
end EMClassification
#print axioms EMClassification.a_genuinely_normalized_native_two_screen_in_a_true_local_foliation_has_one_uniform_metric_lower_bound_simultaneously_for_all_transverse_vectors
