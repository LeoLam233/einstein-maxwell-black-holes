import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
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

theorem ClassificationInput.other_end_actual_any_native_C2_tube_reads_the_same_written_pairing_of_a_true_column_with_the_physical_time_direction
    (H:ClassificationInput (M:=M) (S:=S)) {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (F:B→M)
    (p:M) (x v:B) (hs:∀ᶠ z in 𝓝 x,F z∈(extChartAt STModel p).source)
    (hd:DifferentiableAt ℝ ((extChartAt STModel p) ∘ F) x):
    let e:=extChartAt STModel p
    chartB (coordTensor H.g p) (e (F x)) (fderiv ℝ (e ∘ F) x v) (writtenTime H.timeDirection p (e (F x)))=
      H.g (F x) (mfderiv 𝓘(ℝ,B) STModel F x v) (H.timeDirection (F x)):=by
  dsimp only
  let e:=extChartAt STModel p
  have h0:F x∈e.source:=hs.self_of_nhds
  have hf:MDifferentiableAt 𝓘(ℝ,B) STModel F x:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p F x v v hs hd).1
  have he:MDifferentiableAt STModel STModel e (F x):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using h0)
  have hRead:fderiv ℝ (e ∘ F) x v=chartForward p (F x) (mfderiv 𝓘(ℝ,B) STModel F x v):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x he hf]
    rfl
  have hT:writtenTime H.timeDirection p (e (F x))=chartForward p (F x) (H.timeDirection (F x)):=by
    change mfderiv STModel STModel e (e.symm (e (F x))) (H.timeDirection (e.symm (e (F x))))=_
    rw [e.left_inv h0]
    rfl
  change chartB (coordTensor H.g p) (e (F x)) (fderiv ℝ (e ∘ F) x v) (writtenTime H.timeDirection p (e (F x)))=_
  rw [hRead,hT,chartB_read_at_source H.g p (F x) h0,chartBackward_forward p (F x) h0,chartBackward_forward p (F x) h0]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_native_C2_tube_reads_the_same_written_pairing_of_a_true_column_with_the_physical_time_direction
