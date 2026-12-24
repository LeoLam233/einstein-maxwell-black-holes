import TOD6_HORIZON_ACTUAL_RECOVERED_AFFINE_INTERIOR_UNIT_ARC_R2
import GEODESIC_ACTUAL_NORMAL_WORLD_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The true original unit arc velocity at the recovered interior
ratio is a positive multiple of the same physical normal tip. This
is a readback of the same original endpoint derivative, not a second
choice of affine geodesic. -/
theorem ActualNormalBox.actual_recovered_interior_arc_velocity_reads_same_log_tip
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    (hG : RegularSpray G O) {x y : SpaceTimeModel} (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r)
    (v : SpaceTimeModel) (r : ℝ) (hr : r/2 ∈ Icc (-1:ℝ) 1)
    (hv : ‖(2:ℝ) • v‖ < B.δ) (hLog : B.log x y = r • v) :
    B.tip x y = (r/2) • (A.unitArc (x,(2:ℝ) • v) (r/2)).2 := by
  rw [B.tip_eq hG hx hy]
  have hScale : (r/2) • ((2:ℝ) • v) = r • v := by
    rw [smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hW := B.radial_deriv hG hx hv (r/2) hr
  rw [hScale] at hW
  change fderiv ℝ (A.endpoint x) (r • v) ((2:ℝ) • v) = _ at hW
  rw [←hW,hLog,←hScale,map_smul]

end
end EMClassification
#print axioms EMClassification.ActualNormalBox.actual_recovered_interior_arc_velocity_reads_same_log_tip
