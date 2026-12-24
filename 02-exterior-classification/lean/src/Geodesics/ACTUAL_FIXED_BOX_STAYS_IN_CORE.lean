import GEODESIC_ACTUAL_PHASE_LOCAL_SOLVE_FIXED_BOX

open Set
open scoped Topology ContDiff
namespace EMClassification.GeodesicPath

/-- Shrink initial data so that the whole genuine fixed-box solution, not
just its endpoint, lies in the region where the truncated spray agrees
with the actual spray. -/
theorem actualFixedBox_stays_in_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (p : E) (r : ℝ) (hr : 0 < r)
    (sol : E → C(TimeBox T,E)) (hsol : sol p = ContinuousMap.const _ p)
    (hc : ContinuousAt sol p)
    (U : Set E) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ t : TimeBox T, sol x t ∈ Metric.closedBall p r := by
  have hN : sol ⁻¹' Metric.ball (sol p) r ∈ 𝓝 p :=
    hc (Metric.ball_mem_nhds (sol p) hr)
  obtain ⟨W,hW,hWo,hpW⟩ := mem_nhds_iff.mp hN
  refine ⟨U ∩ W,hU.inter hWo,⟨hpU,hpW⟩,inter_subset_left,?_⟩
  intro x hx t
  have hd : dist (sol x) (sol p) < r := Metric.mem_ball.mp (hW hx.2)
  have hv := (sol x - sol p).norm_coe_le_norm t
  rw [dist_eq_norm] at hd
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have hh : ‖sol x t - p‖ ≤ ‖sol x - sol p‖ := by
    simpa only [ContinuousMap.sub_apply,hsol,ContinuousMap.const_apply] using hv
  exact hh.trans hd.le

end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.actualFixedBox_stays_in_core
