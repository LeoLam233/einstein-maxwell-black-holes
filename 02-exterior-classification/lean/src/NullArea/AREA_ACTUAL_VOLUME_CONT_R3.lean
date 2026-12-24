import NULL_AREA_ACTUAL_VOLUME_RECHART_R5
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualLorentzChartDensity_continuousOn (g : MetricField M) (hg : SmoothTwoTensor g) (p : M) :
    ContinuousOn (chartVolumeDensity (coordTensor g p)) (extChartAt STModel p).target := by
  let S := (extChartAt STModel p).target
  have hD : ContinuousOn (fun z => (coordTensor g p z).det) S := by
    simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
    apply continuousOn_finsetSum
    intro σ _
    apply continuousOn_const.mul
    have hp (s : Finset Ix4) : ContinuousOn (fun z => ∏ i ∈ s, coordTensor g p z (σ i) i) S := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using
          (continuous_const.continuousOn : ContinuousOn (fun _ : SpaceTimeModel => (1:ℝ)) S)
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (actualWrittenMetric_coefficient_contDiffOn g hg p (σ i) i).continuousOn.mul ih
    exact hp Finset.univ
  exact Real.continuous_sqrt.comp_continuousOn hD.abs

end EMClassification
#print axioms EMClassification.actualLorentzChartDensity_continuousOn
