import TOD6_OTHER_END_ACTUAL_A_TRUE_ONE_SIDED_NULL_SHEET_TRANSPORTS_EVERY_BILINEAR_SCREEN_READING_ALL_THE_WAY_TO_ITS_PHYSICAL_CORNER_BY_CONTINUITY_WITH_NO_FAKE_EXTENSION_OF_THE_HORIZON_ACROSS_THE_EDGE_R2
import TOD6_OTHER_END_ACTUAL_AT_ANY_NATIVE_PARAMETER_POINT_OF_A_TRUE_ORDINARY_SHEET_THE_ORIGINAL_NULL_COLUMN_ANNIHILATES_EVERY_TANGENT_AND_THE_ACTUAL_QUADRATIC_SCREEN_DERIVATIVE_WITHOUT_NORMALIZING_OR_MOVING_THE_CHART_R2
import TOD6_OTHER_END_ACTUAL_THE_TRUE_PULLBACK_OF_THE_ORIGINAL_SPACETIME_METRIC_TO_ANY_SINGLE_ACTUAL_SMOOTH_SECTION_HAS_ALL_ITS_PHYSICAL_BILINEAR_COEFFICIENTS_SMOOTH_ON_A_COMMON_NATIVE_OPEN_NEIGHBORHOOD_R2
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

theorem ClassificationInput.a_smooth_sheet_family_that_is_physically_ordinary_only_on_its_open_positive_half_carries_the_same_actual_metric_in_all_native_columns_as_at_its_real_corner_endpoint
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H:ClassificationInput (M:=M) (S:=S))
    (B:V×ℝ→M) (y:V) (r:ℝ)
    (smooth:∀t∈Icc 0 r,∀ᶠ z in 𝓝 (y,t),ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ B z)
    (side:∀t∈Ioo 0 r,B (y,t)∈H.Hplus ∧
      ∀ᶠ z in 𝓝 (y,t),B z∈H.HplusClosed ∧ let L:=mfderiv 𝓘(ℝ,V×ℝ) STModel B z
        H.g (B z) (L (0,1)) (L (0,1))=0):
    let g:=fun t:ℝ=>fun u v:V×ℝ=>H.g (B (y,t)) (mfderiv 𝓘(ℝ,V×ℝ) STModel B (y,t) u) (mfderiv 𝓘(ℝ,V×ℝ) STModel B (y,t) v)
    ∀t∈Icc 0 r,∀u v:V×ℝ,g t u v=g 0 u v:=by
  let E:=V×ℝ
  let I:=𝓘(ℝ,E)
  let w:E:=(0,1)
  let l:=fun t:ℝ=>(y,t)
  let D (a:E):E→L[ℝ]SpaceTimeModel:=mfderiv I STModel B a
  let G (t:ℝ):E→L[ℝ]E→L[ℝ]ℝ:=
    let hG:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (B (l t))
    hG.bilinearComp (D (l t)) (D (l t))
  have lj(t:ℝ):HasDerivAt l w t:=(hasDerivAt_const t y).prodMk (hasDerivAt_id _)
  have sy(t:ℝ)(_ht:t∈Icc 0 r)(u v:E):G t u v=G t v u:=actualMetric_symmetry H.g H.lorentz (B (l t)) (D (l t) u) (D (l t) v)
  let q:=fun (v:E)(z:E)=>H.g (B z) (D z v) (D z v)
  have scm(t:ℝ)(ht:t∈Icc 0 r)(v:E):ContDiffAt ℝ ∞ (q v) (l t):=
    (H.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots B (y,t) (smooth t ht)).self_of_nhds v v
  have cc(v:E):ContinuousOn (fun t=>G t v v) (Icc 0 r):=fun t ht=>((scm t ht v).continuousAt.comp (lj t).continuousAt).continuousWithinAt
  have proper(t:ℝ)(ht:t∈Ioo 0 r)(v:E):HasDerivAt (fun s=>G s v v) 0 t:=by
    have inC:t∈Icc 0 r:=Ioo_subset_Icc_self ht
    have sec:=H.the_true_quadratic_metric_and_radical_readings_on_any_actual_ordinary_chart_are_transported_at_the_given_parameter_point_without_recentring_the_chart_in_the_result B (y,t) w (side t ht).1 ((smooth t inC).mono (fun _ a=>a.of_le (by simp))) (side t ht).2
    have zero:fderiv ℝ (q v) (l t) w=0:=sec.2 v
    have j:=((scm t inC v).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (lj t)
    rw [zero] at j
    exact j
  exact zero_true_quadratic_transport_only_on_the_open_ordinary_half_sheet_identifies_all_bilinear_screen_readings_with_the_original_corner_metric_including_the_endpoint r G sy cc proper
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_smooth_sheet_family_that_is_physically_ordinary_only_on_its_open_positive_half_carries_the_same_actual_metric_in_all_native_columns_as_at_its_real_corner_endpoint
