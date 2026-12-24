import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_full_rank_metric_on_a_true_zero_clock_plane_is_the_explicit_horizontal_metric_of_the_original_section
    (B:ChartBilinear) (T v w:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (safe:1+B T T≠0) (vd:dt v=0) (wd:dt w=0)
    (s:B v T=B T v):
    knActualOriginalSectionTransformedMetricCLM B T dt d v w=
      d*(B v w-((2+B T T)/(1+B T T)^2)*B T v*B T w):=by
  by_cases zero:d=0
  · subst d;simp [knActualOriginalSectionTransformedMetricCLM]
  let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
  have axis(y:E) (dy:dt y=0):A y=y+(-(B T y)/(1+B T T)) • T:=by
    change y+(d⁻¹*(-(d/(1+B T T))*B T y+(1-d/(1+B T T))*dt y)) • T=_
    rw [dy,mul_zero,add_zero]
    congr 2
    field_simp [zero,safe]
  change d*B (A v) (A w)=_
  rw [axis v vd,axis w wd]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,s]
  field_simp [safe];ring

theorem kn_actual_all_six_spatial_slots_of_one_canonical_native_rank_metric_are_smooth_on_every_original_regular_room_without_any_Einstein_or_primitive_equation
    (g:Cov2) (δ:E→ℝ) (O:Set E) (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O) (ds:ContDiffOn ℝ ∞ δ O)
    (safe:∀z∈O,1+g z 0 0≠0) (sy:∀z∈O,∀i:Ix3,g z i.succ 0=g z 0 i.succ) (i j:Ix3):
    let w:=actualRecoveryNativeGaugeFromOldMetric g δ
    ContDiffOn ℝ ∞ (fun z=>actualRankMetric (g z) stationTime (w z) (δ z) i.succ j.succ) O:=by
  intro w
  have calc0(z:E) (hz:z∈O):
      actualRankMetric (g z) stationTime (w z) (δ z) i.succ j.succ=
      δ z*(g z i.succ j.succ-((2+g z 0 0)/(1+g z 0 0)^2)*g z 0 i.succ*g z 0 j.succ):=by
    rw [kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows,sy z hz i]
    have wi(k:Ix3):w z k.succ= -(δ z/(1+g z 0 0))*g z 0 k.succ:=by rfl
    rw [wi,wi]
    by_cases nz:δ z=0
    · rw [nz,zero_mul,zero_mul]
    · field_simp [nz,safe z hz];ring
  have low:ContDiffOn ℝ ∞ (fun z=>1+g z 0 0) O:=contDiffOn_const.add (gs 0 0)
  have high:ContDiffOn ℝ ∞ (fun z=>2+g z 0 0) O:=contDiffOn_const.add (gs 0 0)
  have R:=high.div (low.pow 2) (fun z hz=>pow_ne_zero 2 (safe z hz))
  exact (ds.mul ((gs i.succ j.succ).sub ((R.mul (gs 0 i.succ)).mul (gs 0 j.succ)))).congr (fun z hz=>calc0 z hz)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_rank_metric_on_a_true_zero_clock_plane_is_the_explicit_horizontal_metric_of_the_original_section
#print axioms EMClassification.Tod3.Recovery.kn_actual_all_six_spatial_slots_of_one_canonical_native_rank_metric_are_smooth_on_every_original_regular_room_without_any_Einstein_or_primitive_equation
