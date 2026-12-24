import TOD4_GRAPH_ACTUAL_TILTED_SAME_NONSTATIONARY_EQUATION_LIMIT_R3
import TOD4_GRAPH_ACTUAL_VERTICAL_SPACETIME_DIV_READ_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 5500000 in
/-- The genuine strong limit of the native nonstationary
maximal equation has zero ambient divergence for its own
physical future normal. The exact frozen time source is
reinserted before taking divergence in the same metric. -/
theorem actualGraph_the_same_tilted_classical_jet_residual_reads_zero_original_ambient_normal_divergence
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (u₁ : DifferentiableAt ℝ u x) (u₂ : DifferentiableAt ℝ (fderiv ℝ u) x) :
    let z := actualAxisRepack.symm (u x,x)
    let p := actualGraphVerticalPhysicalSlope u
    let _Q := actualGraphVerticalPhysicalFlux G p
    let F := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    MetricJetAt G z →
    (G z).transpose=G z → (G z).det<0 →
    MetricJetAt (fun y=>(G y)⁻¹) z →
    (∀ i,DifferentiableAt ℝ (fun y=>p y i) z) →
    0<stationaryGraphPressure G p z →
    (∀ i,DifferentiableAt ℝ (F i) (actualGraphFullJetDisplay u x)) →
    actualGraphTiltedWrittenJetResidual F (actualGraphVerticalOriginalLowerSource G)
      (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0 →
    chartVectorDivergence G (stationaryGraphNormalCoord G p) z=0 := by
  intro z p Q F hG hS hN hI hp hP fD Law
  have qD (i : Ix4) : DifferentiableAt ℝ (Q i) (u x,x) := by
    let V := fun q=>chartVolumeDensity G q*stationaryGraphNormalCoord G p q i
    change DifferentiableAt ℝ (V∘actualAxisRepack.symm) (u x,x)
    have D : DifferentiableAt ℝ V z :=
      (chartVolume_differentiable G z hG hN).mul (stationaryGraphNormalCoord_differentiable G p z hI hp hP i)
    exact D.comp (u x,x) actualAxisRepack.symm.differentiableAt
  have law := Law
  rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
    F (actualGraphVerticalOriginalLowerSource G) u x u₁ u₂ fD] at law
  have D := sub_eq_zero.mp law
  have E (i : Ix3) : (Q i.succ∘actualGraphVerticalRead u) = F i∘actualGraphFullJetDisplay u := by
    funext y
    exact actualGraph_frozen_jet_flux_same_true_regraph_slope G u i.succ y (u y)
  have src : actualGraphVerticalSource Q u x=actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay u x) :=
    actualGraph_regraph_original_time_source_from_same_full_jet G u x qD
  apply (actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph
    G p u x u₁ hG hS hN hI hp hP).mpr
  change (∑ i : Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) x)=
    actualGraphVerticalSource Q u x
  simp_rw [E,src]
  exact D

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_tilted_classical_jet_residual_reads_zero_original_ambient_normal_divergence
