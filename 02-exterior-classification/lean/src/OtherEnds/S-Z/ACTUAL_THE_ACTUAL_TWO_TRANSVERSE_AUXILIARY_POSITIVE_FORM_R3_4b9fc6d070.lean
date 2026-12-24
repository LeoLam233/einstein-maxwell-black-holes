import TOD6_OTHER_END_ACTUAL_ANY_TRUE_ORDINARY_NULL_GENERATOR_PARAMETERIZATION_HAS_VANISHING_RADICAL_DERIVATIVE_OF_ITS_OWN_PHYSICAL_SCREEN_METRIC_FROM_THE_ORIGINAL_HORIZON_GEODESICITY_WITHOUT_AN_EXTERNAL_QUOTIENT_ASSUMPTION_R3
import TOD6_OTHER_END_ACTUAL_EVERY_PAIR_OF_PHYSICAL_VECTORS_IN_THE_TRUE_NULL_TANGENT_HYPERPLANE_IS_PAIRED_BY_THE_EUCLIDEAN_PRODUCT_OF_THEIR_TWO_ACTUAL_ORTHONORMAL_SCREEN_ROWS_R2
import TOD6_OTHER_END_ACTUAL_THE_TIME_LINES_OF_THE_EXACT_HEIGHT_ZERO_GENERATOR_CHART_ARE_ITS_OWN_TRUE_METRIC_RADICAL_ORBITS_THROUGH_EVERY_NEARBY_SCREEN_LABEL_R2
import GEODESIC_ACTUAL_NORMAL_STATION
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

theorem ClassificationInput.ActualHorizonGraphBox.the_two_transverse_columns_of_the_true_inverse_generator_chart_have_the_exact_original_Euclidean_screen_pairing_at_the_center
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (k X Y:TVec p) (ne:k≠0) (kn:H.g p k k=0) (sc:LightScreen (H.g p) k X Y)
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (U:OriginalGeneratorTubeParameters→SpaceTimeModel)
    (u0:U 0=0) (wc:DifferentiableAt ℝ W 0) (uc:DifferentiableAt ℝ U 0) (inv:∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters),W (U q)=q)
    (rows:∀v:TVec p,let x:=fderiv ℝ W 0 (D.L.symm (chartForward p p v))
      x.2.2=H.g p k v ∧ x.2.1=(H.g p X v,H.g p Y v)):
    let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    ∀a b:ℝ×ℝ,chartB G 0 (fderiv ℝ U 0 (0,(a,0))) (fderiv ℝ U 0 (0,(b,0)))=a.1*b.1+a.2*b.2:=by
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  have dw:HasFDerivAt W (fderiv ℝ W 0) (U 0):=u0.symm ▸ wc.hasFDerivAt
  have inv':W ∘ U=ᶠ[𝓝 (0:OriginalGeneratorTubeParameters)] id:=inv
  have idj:=((dw.comp 0 uc.hasFDerivAt).congr_of_eventuallyEq (show id=ᶠ[𝓝 (0:OriginalGeneratorTubeParameters)] W ∘ U from inv'.symm)).unique (hasFDerivAt_id (0:OriginalGeneratorTubeParameters))
  have jac(q:OriginalGeneratorTubeParameters):fderiv ℝ W 0 (fderiv ℝ U 0 q)=q:=DFunLike.congr_fun idj q
  let E:=fun a:ℝ×ℝ=>fderiv ℝ U 0 (0,(a,0))
  let T:=fun a:ℝ×ℝ=>chartBackward p p (D.L (E a))
  have src:p∈(extChartAt STModel p).source:=mem_extChartAt_source p
  have tr(a:ℝ×ℝ):fderiv ℝ W 0 (D.L.symm (chartForward p p (T a)))=(0,(a,0)):=by
    change fderiv ℝ W 0 (D.L.symm (chartForward p p (chartBackward p p (D.L (E a)))))=_
    rw [chartForward_backward p p src,D.L.symm_apply_apply];exact jac _
  have trueRows(a:ℝ×ℝ):H.g p k (T a)=0 ∧ H.g p X (T a)=a.1 ∧ H.g p Y (T a)=a.2:=by
    have rk:=rows (T a)
    change (fderiv ℝ W 0 (D.L.symm (chartForward p p (T a)))).2.2=_ ∧ (fderiv ℝ W 0 (D.L.symm (chartForward p p (T a)))).2.1=_ at rk
    rw [tr a] at rk
    exact ⟨rk.1.symm,congrArg Prod.fst rk.2.symm,congrArg Prod.snd rk.2.symm⟩
  change ∀a b:ℝ×ℝ,chartB G 0 (E a) (E b)=a.1*b.1+a.2*b.2
  intro a b
  have physical:chartB G 0 (E a) (E b)=H.g p (T a) (T b):=by
    change chartB (nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L) 0 (E a) (E b)=_
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,chartB_read_at_source _ p p src]
  change chartB G 0 (E a) (E b)=_
  rw [physical,H.the_physical_bilinear_form_on_an_actual_null_tangent_hyperplane_is_exactly_the_Euclidean_pairing_of_its_two_genuine_screen_readings p k X Y ne kn sc (T a) (T b) (trueRows a).1 (trueRows b).1,
    (trueRows a).2.1,(trueRows b).2.1,(trueRows a).2.2,(trueRows b).2.2]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_two_transverse_columns_of_the_true_inverse_generator_chart_have_the_exact_original_Euclidean_screen_pairing_at_the_center
