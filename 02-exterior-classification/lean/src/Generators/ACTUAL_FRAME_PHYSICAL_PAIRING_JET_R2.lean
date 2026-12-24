import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_COVECTOR_JET

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_horizon_frame_metric_pairing_written_germ
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (u v : ℝ → SpaceTimeModel) (p : M) (t : ℝ)
    (h : β t ∈ (extChartAt STModel p).source) :
    (fun s => H.g (β s) (u s) (v s)) =ᶠ[𝓝 t]
      (fun s => chartB (coordTensor H.g p) (extChartAt STModel p (β s))
        (chartForward p (β s) (u s)) (chartForward p (β s) (v s))) := by
  filter_upwards [hβ.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem h)] with s hs
  have hB := chartB_read_right H.g p (β s) hs (chartForward p (β s) (u s)) (v s)
  exact ((congrArg (fun w => H.g (β s) w (v s)) (chartBackward_forward p (β s) hs (u s))).symm.trans hB.symm)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_metric_pairing_written_germ