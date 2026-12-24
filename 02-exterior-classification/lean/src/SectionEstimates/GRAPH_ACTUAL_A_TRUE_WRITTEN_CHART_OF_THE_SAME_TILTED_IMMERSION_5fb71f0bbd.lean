import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import GEODESIC_ACTUAL_CHART_CONE_R2
namespace EMClassification.Tod4
open Set Function Filter Topology Matrix Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section

/-- The original chart cone already forces the same nonzero
graph tangent orthogonal to an actual unit timelike normal to
be spacelike. No auxiliary Lorentz frame or Minkowski isometry
has to be furnished independently for the maximal-graph limit. -/
theorem actualGraph_the_original_written_chart_cone_pays_strict_positivity_of_the_same_tilted_graph_tangents
    (G : Cov2) (U : Set SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (C : ChartCone G U V) (u : SpaceModel→ℝ) (x : SpaceModel)
    (uD : DifferentiableAt ℝ u x) (J : actualStationaryGraphWrittenInclusion u x∈U)
    (n : SpaceTimeModel)
    (N : chartB G (actualStationaryGraphWrittenInclusion u x) n n= -1)
    (orth : ∀ a,chartB G (actualStationaryGraphWrittenInclusion u x) n
      (fderiv ℝ (actualStationaryGraphWrittenInclusion u) x a)=0) :
    ∀ v : SpaceModel,v≠0→0<endMatrixPair (actualGraphImmersionNativeH G (actualStationaryGraphWrittenInclusion u) x) v v := by
  intro v nz
  let j := actualStationaryGraphWrittenInclusion u
  let p := fderiv ℝ j x v
  have nzp : p≠0 := by
    intro z
    apply nz
    apply actualStationaryGraph_written_tangent_injective u x uD
    change p=fderiv ℝ j x 0
    rw [map_zero]
    exact z
  rw [norm_cut_true_metric_all_slots G j (actualGraphImmersionNativeH G j) x v v (fun _ _=>rfl)]
  change 0<chartB G (j x) p p
  by_contra! causal
  have nt : chartB G (j x) n n<0 := by linarith only [N]
  have z : chartB G (j x) p n=0 := by
    rw [(C.metric _ J).2.2 p n]
    exact orth v
  exact C.pair_ne_zero J nzp causal nt z

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_original_written_chart_cone_pays_strict_positivity_of_the_same_tilted_graph_tangents
