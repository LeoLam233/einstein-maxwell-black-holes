import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_HORIZON_HAS_ITS_ALL_ORDERS_PHYSICAL_CHART_WHOSE_ACTUAL_ZERO_FACE_IS_THE_TRUE_SHEET_AND_WHOSE_ANGULAR_ROWS_ARE_THE_TRUE_METRIC_SCREEN_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_CURVE_WRITTEN_IN_AN_ACTUAL_AFFINE_SPACETIME_BOX_HAS_ITS_INTRINSIC_NONZERO_NULL_VELOCITY_AND_EXACT_PHYSICAL_METRIC_WITHOUT_ANY_AMBIENT_LIFT_HYPOTHESIS_R3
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

theorem ClassificationInput.ActualHorizonGraphBox.the_true_manifold_jet_of_the_native_read_at_its_original_event_is_exactly_its_written_jet_on_the_original_chart_forward_tangent
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (wc:DifferentiableAt ℝ W 0):
    let e:=extChartAt STModel p
    let read:=fun x:M=>W (D.L.symm (e x-e p))
    ∀v:TVec p,mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) read p v=fderiv ℝ W 0 (D.L.symm (chartForward p p v)):=by
  let e:=extChartAt STModel p
  let z:=e p
  let N:=fun x:SpaceTimeModel=>D.L.symm (x-z)
  let A:=W ∘ N
  have nz:N z=0:=by change D.L.symm (z-z)=0;rw [sub_self,map_zero]
  have en:HasFDerivAt N D.L.symm.toContinuousLinearMap z:=by
    have t:HasFDerivAt (fun x:SpaceTimeModel=>x-z) (ContinuousLinearMap.id ℝ SpaceTimeModel) z:=(hasFDerivAt_id z).sub_const z
    exact D.L.symm.toContinuousLinearMap.hasFDerivAt.comp z t
  have wr:HasFDerivAt W (fderiv ℝ W 0) (N z):=nz.symm ▸ wc.hasFDerivAt
  have a:HasFDerivAt A ((fderiv ℝ W 0).comp D.L.symm.toContinuousLinearMap) z:=wr.comp z en
  have src:p∈(extChartAt STModel p).source:=mem_extChartAt_source p
  have ce:MDifferentiableAt STModel STModel e p:=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [extChartAt_source] using src)
  have ca:MDifferentiableAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A z:=mdifferentiableAt_iff_differentiableAt.mpr a.differentiableAt
  change ∀v:TVec p,mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (A ∘ e) p v=fderiv ℝ W 0 (D.L.symm (chartForward p p v))
  intro v
  let e₀:M→SpaceTimeModel:=fun x=>e x
  have e0:MDifferentiableAt STModel STModel e₀ p:=ce
  have ez:e₀ p=z:=rfl
  have c:=mfderiv_comp_apply_of_eq p ca e0 ez v
  change mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (A ∘ e₀) p v=_
  refine c.trans ?_
  rw [mfderiv_eq_fderiv,a.fderiv]
  rfl
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_true_manifold_jet_of_the_native_read_at_its_original_event_is_exactly_its_written_jet_on_the_original_chart_forward_tangent
