import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_PHYSICAL_SPACETIME_SHIFT_ONE_FORM_PULLED_TO_THE_GENUINE_GRAPH_AUTOMATICALLY_GLUES_THE_AXIAL_SCALAR_ACROSS_ALL_ORIGINAL_SPATIAL_CHARTS_M62
import integration_tod3.RestActualTrueHarmonicSlice
import integration_tod3.RestActualFoliationVolume

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic PairedGeometry SpinClifford
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {B M:Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def knActualOriginalSectionIntrinsicMetric (A:ActualSpatialMetricAtlas B) (σ:B→M)
    (G:MetricField M) (q:B) (z:SpaceModel):SpinRealMatrix:=
  Matrix.of (fun i j=>G (σ ((A.chart q).symm z))
    (mfderiv CutModel STModel (σ∘(A.chart q).symm) z (endUnitAxis i))
    (mfderiv CutModel STModel (σ∘(A.chart q).symm) z (endUnitAxis j)))

theorem kn_actual_a_single_genuine_adapted_original_spacetime_chart_and_the_real_clock_generator_pay_all_six_spatial_and_all_three_mixed_atlas_slots
    (A:ActualSpatialMetricAtlas B) (σ:B→M) (G:MetricField M) (T:(x:M)→TVec x)
    (q:B) (z:SpaceModel) (κ:SpaceTimeModel→M) (t:ℝ) (g:Cov2):
    let S:=restTimeWrittenSlice t
    let x:=S z
    let D:=mfderiv STModel STModel κ x
    (σ∘(A.chart q).symm)=ᶠ[𝓝 z](κ∘S) →
    MDifferentiableAt STModel STModel κ x → T (κ x)=D (eAxis 0) →
    (∀i j,g x i j=G (κ x) (D (eAxis i)) (D (eAxis j))) →
    knActualOriginalSectionIntrinsicMetric A σ G q z=restMassPhysicalSpatialBlock g x ∧
      knActualOriginalSectionCovector A σ (fun y=>G y (T y)) q z=fun i=>g x 0 i.succ:=by
  intro S x D matchF kc clk coord
  let F:=σ∘(A.chart q).symm
  have loc:F z=κ x:=matchF.self_of_nhds
  have sd:=rest_time_written_slice_hasFDerivAt t z
  have kd:MDifferentiableAt CutModel STModel S z:=mdifferentiableAt_iff_differentiableAt.mpr sd.differentiableAt
  have der:=matchF.mfderiv_eq (I:=CutModel) (I':=STModel)
  rw [mfderiv_comp z kc kd,mfderiv_eq_fderiv,sd.fderiv] at der
  have axis (i:Ix3):mfderiv CutModel STModel F z (endUnitAxis i)=D (eAxis i.succ):=by
    have step:=congrArg (fun L:SpaceModel→L[ℝ]SpaceTimeModel=>L (endUnitAxis i)) der
    change mfderiv CutModel STModel F z (endUnitAxis i)=D (restSpatialToSpaceTime (endUnitAxis i)) at step
    rwa [rest_spatial_to_true_axes] at step
  constructor
  · ext i j
    change G (F z) (mfderiv CutModel STModel F z (endUnitAxis i)) (mfderiv CutModel STModel F z (endUnitAxis j))=g x i.succ j.succ
    rw [axis i,axis j,loc]
    exact (coord _ _).symm
  · funext i
    change G (F z) (T (F z)) (mfderiv CutModel STModel F z (endUnitAxis i))=g x 0 i.succ
    rw [axis i,loc,clk]
    exact (coord _ _).symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_genuine_adapted_original_spacetime_chart_and_the_real_clock_generator_pay_all_six_spatial_and_all_three_mixed_atlas_slots
