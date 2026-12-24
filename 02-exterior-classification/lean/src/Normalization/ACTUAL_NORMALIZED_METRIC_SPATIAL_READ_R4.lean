import TOD2_NORM_NULL_ACTUAL_COMMON_PHASE_INPUT
import TOD2_NORM_ORIGINAL_ACTUAL_LAPSE_SHIFT_READ_R4

/-! The h in the exact same phase is the induced metric of
the very same original end, not a model transverse metric. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff BigOperators Matrix
noncomputable section
set_option maxRecDepth 4540
set_option maxHeartbeats 2450000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem norm_real_cut_spatial_pair_original_h (x : E) (hx : H.R<‖x‖) (u v : E) :
    H.normRealFlowCutTensor H.g x (0,u) (0,v)=endMatrixPair (H.endMetric x) u v := by
  let p := H.selectedEnd.ι x
  let j := H.endMap p
  let A := mfderiv CutModel STModel H.selectedEnd.ι x
  have hp : p∈(extChartAt STModel p).source := mem_extChartAt_source p
  have ht := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show p∈(chartAt SpaceTimeModel p).source by simpa only [extChartAt_source] using hp)
  have read (w:E) : fderiv ℝ j x w=chartForward p p (A w) := by
    change fderiv ℝ ((extChartAt STModel p) ∘ H.selectedEnd.ι) x w=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp x ht (H.tailCut_diff hx)]
    rfl
  have value :
      chartB (coordTensor H.g p) (j x) (chartForward p p (A u)) (chartForward p p (A v))=
      H.g p (A u) (A v) := H.chartPair p hp (A u) (A v)
  have q := norm_cut_true_metric_all_slots (coordTensor H.g p) j H.endMetric x u v
    (Filter.Eventually.self_of_nhds (H.endMetric_germ p hx hp))
  rw [read u,read v,value] at q
  have out : H.normRealFlowCutTensor H.g x (0,u) (0,v)=H.g p (A u) (A v) := by
    unfold normRealFlowCutTensor
    simp only [zero_smul,zero_add]
    rfl
  exact out.trans q.symm

theorem norm_real_normalized_cut_spatial_pair_original_h
    (Q : E→L[ℝ]E) (x : E) (hx : H.R<‖Q x‖) (i j : Ix3) :
    H.normActualNormalizedSpatialMetric Q x i j=
      H.normRealFlowCutTensor H.g (Q x) (0,Q (endUnitAxis i)) (0,Q (endUnitAxis j)) := by
  rw [H.norm_real_cut_spatial_pair_original_h _ hx]
  unfold normActualNormalizedSpatialMetric endMatrixPair
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem norm_real_normalized_cut_time_pair_original_f
    (a : ℝ) (Q : E→L[ℝ]E) (x : E) :
    -(H.normActualNormalizedNullLapse a Q x)=
      H.normRealFlowCutTensor H.g (Q x) (a⁻¹,0) (a⁻¹,0) := by
  unfold normActualNormalizedNullLapse normOriginalActualLapseSquare normRealFlowCutTensor
  let p := H.selectedEnd.ι (Q x)
  let A := mfderiv CutModel STModel H.selectedEnd.ι (Q x)
  let u := H.T p
  change -(a⁻¹^2*(-H.g p u u))=H.g p (a⁻¹ • u+A 0) (a⁻¹ • u+A 0)
  rw [map_zero,add_zero,map_smul]
  have left : ((H.g p) (a⁻¹ • u)) u=a⁻¹*((H.g p) u) u := by
    rw [map_smul]
    rfl
  rw [left,smul_eq_mul]
  ring

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_cut_spatial_pair_original_h
#print axioms EMClassification.ClassificationInput.norm_real_normalized_cut_spatial_pair_original_h
#print axioms EMClassification.ClassificationInput.norm_real_normalized_cut_time_pair_original_f
