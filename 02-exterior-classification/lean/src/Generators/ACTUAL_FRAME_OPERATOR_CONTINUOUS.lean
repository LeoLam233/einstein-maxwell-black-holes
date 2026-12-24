import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_ALL_PHYSICAL_CHARTS_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_horizon_frame_operator_continuousOn
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (j : M)
    (hL : ContinuousOn (horizonFrameWrittenGenerator L j) (extChartAt STModel j).target)
    (hLam : ContDiffOn ℝ 1 (horizonFrameWrittenCovector lam j) (extChartAt STModel j).target) :
    ContinuousOn (H.originalHorizonFrameOperator β L lam j)
      (β ⁻¹' (extChartAt STModel j).source) := by
  have hΓ := actualChartGamma_smooth H.g H.g_smooth H.lorentz j
  have hD : ContinuousOn (fderiv ℝ (horizonFrameWrittenCovector lam j))
      (extChartAt STModel j).target :=
    (hLam.fderiv_of_isOpen (isOpen_extChartAt_target j) (m:=0) (by norm_num)).continuousOn
  have hOp := horizon_generator_frame_linear_continuousOn (coordTensor H.g j)
    (horizonFrameWrittenGenerator L j) (horizonFrameWrittenCovector lam j)
    (extChartAt STModel j).target hΓ.continuousOn hL hLam.continuousOn hD
  exact hOp.comp ((continuousOn_extChartAt j).comp hβ.continuousOn (fun _ h => h))
    (fun t ht => (extChartAt STModel j).map_source ht)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_operator_continuousOn