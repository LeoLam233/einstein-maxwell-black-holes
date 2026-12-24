import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
open GeodesicPath
namespace ActualChartIVP
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}

/-- An actual joint exponential chart has a common velocity radius
for all sufficiently close source points, because the point and
velocity are a single smooth IVP parameter. -/
theorem product_velocity_radius (A : ActualChartIVP G O z) :
    ∃ r > (0:ℝ), ∀ x : SpaceTimeModel, ‖x-z‖ < r →
      ∀ v : SpaceTimeModel, ‖v‖ < r → (x,v) ∈ A.domain := by
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp A.domain_open (z,0) A.domain_mem
  refine ⟨r,hr,fun x hx v hv => hBall ?_⟩
  change dist (x,v) (z,0) < r
  rw [dist_eq_norm]
  change ‖(x-z,v-0)‖ < r
  rw [Prod.norm_def,sub_zero,max_lt_iff]
  exact ⟨hx,hv⟩

end
end ActualChartIVP
end EMClassification
#print axioms EMClassification.ActualChartIVP.product_velocity_radius
