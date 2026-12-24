import TOD6_OTHER_END_ACTUAL_IN_EVERY_GENUINE_NORMALIZED_ORDINARY_HORIZON_ROOM_THE_FULL_ORIGINAL_PHYSICAL_METRIC_OF_ITS_ACTUAL_SWEEP_IS_THE_METRIC_OF_THE_SAME_ZERO_TIME_SCREEN_AFTER_DISCARDING_BOTH_NATIVE_TIME_COMPONENTS_R3
import TOD6_OTHER_END_ACTUAL_THE_TWO_TRUE_ANGULAR_COLUMNS_AND_THE_CLOCK_COLUMN_OF_AN_ACTUAL_NORMALIZED_NULL_FOLIATION_ARE_READ_BACK_BY_ITS_RECIPROCAL_MANIFOLD_JACOBIAN_AND_HAVE_THE_ORIGINAL_SCREEN_METRIC_R6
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_angular_metric_extracted_from_the_actual_ordinary_time_sweep_is_the_standard_positive_pairing_at_its_chosen_unnormalized_clock_origin
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(u v:ℝ×ℝ):
    A.actualNativeAngleMetric 0 u v=u.1*v.1+u.2*v.2:=by
  let Y:=ℝ×ℝ;let E:=ℝ×Y;let Z:=OriginalGeneratorTubeParameters
  let ins:E→L[ℝ]Z:=(ContinuousLinearMap.fst ℝ ℝ Y).prod ((ContinuousLinearMap.snd ℝ ℝ Y).prod (0:E→L[ℝ]ℝ))
  have iz:ins 0=0:=map_zero ins
  have dif:MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,Z) ins 0:=mdifferentiableAt_iff_differentiableAt.mpr ins.differentiableAt
  have d:mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Z) ins 0=ins:=by rw [mfderiv_eq_fderiv];exact ins.hasFDerivAt.fderiv
  have atI:MDifferentiableAt 𝓘(ℝ,Z) STModel A.toPhysical (ins 0):=iz.symm ▸ A.smooth_to.self_of_nhds.mdifferentiableAt (by simp)
  have sweep:A.actualTimeAngleSweep=A.toPhysical∘ins:=rfl
  have off:A.actualTimeAngleSweep (0,0)=p:=A.to_zero
  have read(b:Y):mfderiv 𝓘(ℝ,E) STModel A.actualTimeAngleSweep (0,0) (0,b)=mfderiv 𝓘(ℝ,Z) STModel A.toPhysical 0 (0,(b,0)):=by
    change mfderiv 𝓘(ℝ,E) STModel A.actualTimeAngleSweep 0 (0,b)=_
    rw [sweep,mfderiv_comp 0 atI dif,d,iz];rfl
  change H.g (A.actualTimeAngleSweep (0,0)) (mfderiv 𝓘(ℝ,E) STModel A.actualTimeAngleSweep (0,0) (0,u)) (mfderiv 𝓘(ℝ,E) STModel A.actualTimeAngleSweep (0,0) (0,v))=_
  rw [read u,read v,off]
  exact A.the_original_metric_on_the_two_actual_source_columns_of_its_native_angular_screen_is_exactly_the_Euclidean_pairing u v
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_angular_metric_extracted_from_the_actual_ordinary_time_sweep_is_the_standard_positive_pairing_at_its_chosen_unnormalized_clock_origin
