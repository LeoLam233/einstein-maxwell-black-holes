import TOD6_OTHER_END_ACTUAL_THE_VERY_SAME_ORIGINAL_MARKED_GENERATOR_NONAFFINITY_IS_THE_COVARIANT_TIME_RATE_OF_ITS_PARALLEL_NULL_VECTOR_AT_EVERY_POINT_OF_AN_ACTUAL_PHYSICAL_FIRST_SCREEN_DISK_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual affine chart, arbitrary displaced point. Transform the two
real Fréchet derivatives and the genuine original Levi-Civita coefficient
at that point; no coordinate invariance of a formal name is assumed. -/
theorem ClassificationInput.other_end_actual_normalized_covariant_rate_at_all_displaced_points_rolls_back_to_the_same_original_chart_metric
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o:SpaceTimeModel) (T:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (j V:E→SpaceTimeModel) (q d:E) (κ:ℝ) (hs:j q∈(extChartAt STModel p).target)
    (hj:DifferentiableAt ℝ j q) (hV:DifferentiableAt ℝ V q) :
    let G:=coordTensor H.g p
    let F:=nullFluxBoxMetric G o T
    let u:=fun x:E => T.symm (j x-o)
    let v:=fun x:E => T.symm (V x)
    normCutPullNabla F u v q d=κ • v q → normCutPullNabla G j V q d=κ • V q := by
  dsimp only
  intro hRate
  let G:=coordTensor H.g p
  let F:=nullFluxBoxMetric G o T
  let u:=fun x:E => T.symm (j x-o)
  let v:=fun x:E => T.symm (V x)
  have hU:HasFDerivAt u (T.symm.toContinuousLinearMap.comp (fderiv ℝ j q)) q:=
    T.symm.toContinuousLinearMap.hasFDerivAt.comp q (hj.hasFDerivAt.sub_const o)
  have hK:HasFDerivAt v (T.symm.toContinuousLinearMap.comp (fderiv ℝ V q)) q:=
    T.symm.toContinuousLinearMap.hasFDerivAt.comp q hV.hasFDerivAt
  have hBase:o+T (u q)=j q:=by change o+T (T.symm (j q-o))=j q;rw [T.apply_symm_apply,add_comm o,sub_add_cancel]
  have ht:o+T (u q)∈(extChartAt STModel p).target:=hBase.symm ▸ hs
  have hΓ:=horizon_affine_metric_connection_slots G o (u q) T (coordTensor_symm H.g H.lorentz p)
    (chartB_symm H.g H.lorentz p _) (actualMetricJetAt H.g H.g_smooth p _ ht)
    (actualWritten_lorentz_det_negative H.g H.lorentz p ht) (H.actual_horizon_affine_connection_and_jet p o T ht).2
    (T.symm (fderiv ℝ j q d)) (T.symm (V q))
  have hT:=congrArg T hRate
  change T (fderiv ℝ v q d+chartGamma F (u q) (fderiv ℝ u q d) (v q))=T (κ • v q) at hT
  rw [hK.fderiv,hU.fderiv,T.map_add,T.map_smul] at hT
  change T (T.symm (fderiv ℝ V q d))+T (chartGamma F (u q) (T.symm (fderiv ℝ j q d)) (T.symm (V q)))=κ • T (T.symm (V q)) at hT
  rw [T.apply_symm_apply,hΓ,hBase,T.apply_symm_apply,T.apply_symm_apply] at hT
  exact hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_normalized_covariant_rate_at_all_displaced_points_rolls_back_to_the_same_original_chart_metric
