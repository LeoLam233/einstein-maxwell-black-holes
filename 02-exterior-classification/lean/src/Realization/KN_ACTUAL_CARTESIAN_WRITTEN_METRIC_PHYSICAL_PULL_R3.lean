
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6
import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2

/-! Uniformly in the angular directions, the compact coefficient
matrix really is the coordinate tensor of the original BL metric
in its unique shifted Cartesian chart. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1860000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_compact_cartesian_written_metric_reads_native_pull (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=(knActualCartesianWrite P).symm
    ∀(z:knActualShiftedFourCartesianOpen P),
      knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹)≠0→
      ∀u v:E,knActualNativeBLMetric P (f z) (mfderiv STModel STModel f z u)
        (mfderiv STModel STModel f z v)=chartB (knActualCompactWrittenMetric P) z.val u v := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=(knActualCartesianWrite P).symm
  change ∀z:knActualShiftedFourCartesianOpen P,_
  intro z D u v
  let J:E→L[ℝ]E:=mfderiv STModel STModel f z
  let G:E→L[ℝ]E→L[ℝ]ℝ:=knActualNativeBLMetric P (f z)
  let x:=spatialOf z.val
  let q:=‖x‖⁻¹
  let n:=WithLp.ofLp (originalActualEuclideanDirection x)
  have r: knActualCartesianSpatialCL z.val=x:=kn_actual_shifted_Cartesian_spatial_projection_is_published z.val
  have A (i j:Ix4) : G (J (eAxis i)) (J (eAxis j))=knActualCompactWrittenMetric P z.val i j:=by
    have K := kn_actual_same_native_metric_pulls_exactly_to_shifted_compact_metric P z (eAxis i) (eAxis j)
    have R : G (J (eAxis i)) (J (eAxis j))=knActualCompactBilinear P q n (axisRead 0 (eAxis i))
        (axisRead 0 (eAxis j)) (WithLp.ofLp (knActualCartesianSpatialCL (eAxis i)))
        (WithLp.ofLp (knActualCartesianSpatialCL (eAxis j))) := by
      dsimp only at K
      rw [r] at K
      exact K
    exact R.trans (kn_actual_same_compact_bilinear_equals_exact_native_axes P q n D i j)
  change G (J u) (J v)=_
  rw [chartB_eval]
  conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [A,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_compact_cartesian_written_metric_reads_native_pull
