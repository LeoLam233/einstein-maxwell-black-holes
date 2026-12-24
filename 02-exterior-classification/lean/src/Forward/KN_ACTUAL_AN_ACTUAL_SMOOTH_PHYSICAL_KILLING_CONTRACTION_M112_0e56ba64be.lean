import integration_tod3.RestActualNativeSpacetimeTensorPull
import integration_tod3.RestActualOriginalGraphNativeLapse
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension
    (B:MetricField M) (s:V→M) (x:V) (p:M) (src:s x∈(extChartAt STModel p).source)
    (sd:MDifferentiableAt 𝓘(ℝ,V) STModel s x) (n:TVec (s x)):
    let χ:=extChartAt STModel p
    let η:=chartForward p (s x) n
    let g:=coordTensor B p
    (∀v:TVec (s x),chartB g (χ (s x)) η (chartForward p (s x) v)=B (s x) n v) ∧
      ∀v:V,chartB g (χ (s x)) η (fderiv ℝ (χ∘s) x v)=B (s x) n (mfderiv 𝓘(ℝ,V) STModel s x v):=by
  intro χ η g
  have all(v:TVec (s x)):chartB g (χ (s x)) η (chartForward p (s x) v)=B (s x) n v:=by
    change chartB (coordTensor B p) (extChartAt STModel p (s x)) (chartForward p (s x) n) (chartForward p (s x) v)=_
    rw [chartB_read_right B p (s x) src,chartBackward_forward p (s x) src]
  refine ⟨all,?_⟩
  intro v
  have ad:=mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show s x∈(chartAt SpaceTimeModel p).source by simpa only [extChartAt_source] using src)
  have jac:fderiv ℝ (χ∘s) x=(chartForward p (s x)).comp (mfderiv 𝓘(ℝ,V) STModel s x):=by
    rw [←mfderiv_eq_fderiv]
    exact mfderiv_comp x ad sd
  have cv:fderiv ℝ (χ∘s) x v=chartForward p (s x) (mfderiv 𝓘(ℝ,V) STModel s x v):=
    congrArg (fun L:V→L[ℝ]SpaceTimeModel=>L v) jac
  exact (congrArg (chartB g (χ (s x)) η) cv).trans (all _)
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension
