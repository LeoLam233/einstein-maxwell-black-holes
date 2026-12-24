import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ZERO_HEIGHT_TUBE_READS_ITS_PHYSICAL_RADICAL_CLOCK_AND_NULL_TRANSVERSE_AS_THE_TWO_TRUE_WRITTEN_COLUMNS_AND_UNIT_MIXED_PAIR_AT_EACH_DISPLACED_POINT_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intrinsic comparison is what allows a finite kappa chart and a finite
Taylor chart to be different without silently changing the scalar. -/
theorem ClassificationInput.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (F:E→M) (x u v:E)
    (hS:∀ᶠ y in 𝓝 x,F y∈(extChartAt STModel p).source)
    (hD:DifferentiableAt ℝ ((extChartAt STModel p) ∘ F) x):
    MDifferentiableAt 𝓘(ℝ,E) STModel F x ∧
      immersionMetric (coordTensor H.g p) ((extChartAt STModel p) ∘ F) x u v=
        H.g (F x) (mfderiv 𝓘(ℝ,E) STModel F x u) (mfderiv 𝓘(ℝ,E) STModel F x v) := by
  let e:=extChartAt STModel p
  have hs:F x∈e.source:=hS.self_of_nhds
  have ht:e (F x)∈e.target:=e.map_source hs
  have hi:MDifferentiableOn STModel STModel e.symm e.target:=mdifferentiableOn_extChartAt_symm
  have hi':MDifferentiableAt STModel STModel e.symm (e (F x)):=(hi _ ht).mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds ht)
  have he:MDifferentiableAt STModel STModel e (F x):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hs)
  have hW:MDifferentiableAt 𝓘(ℝ,E) STModel (e ∘ F) x:=mdifferentiableAt_iff_differentiableAt.mpr hD
  have hF:MDifferentiableAt 𝓘(ℝ,E) STModel F x:=(hi'.comp x hW).congr_of_eventuallyEq
    (hS.mono (fun y hy => (e.left_inv hy).symm))
  have read(w:E):fderiv ℝ (e ∘ F) x w=chartForward p (F x) (mfderiv 𝓘(ℝ,E) STModel F x w):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x he hF]
    rfl
  refine ⟨hF,?_⟩
  change chartB (coordTensor H.g p) (e (F x)) (fderiv ℝ (e ∘ F) x u) (fderiv ℝ (e ∘ F) x v)=_
  rw [read u,read v,chartB_read_at_source H.g p (F x) hs,chartBackward_forward p (F x) hs,chartBackward_forward p (F x) hs]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
