import TOD2_FORWARD_KN_ACTUAL_THE_SAME_PHYSICAL_FOUR_DIMENSIONAL_GAUSS_ADAPTATION_COMPUTES_BOTH_THE_TRUE_ATLAS_METRIC_AND_THE_COVARIANT_SHIFT_IN_EVERY_ORIGINAL_GRAPH_ROOM_M63
import integration_tod3.RecoveryActualElectricNormTrueChart
import TOD2_FORWARD_KN_ACTUAL_THE_OLD_KILLING_NORM_AND_BOTH_GENUINE_ERNST_SCALARS_PAY_THE_TRUE_SHIFT_LENGTH_AND_THE_ORIGINAL_ROTATION_CONSTANT_M51

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 PairedGeometry SpinClifford SpatialChartCovariance RestHarmonic StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
variable {B M:Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_the_inverse_metric_quadratic_price_of_any_true_graph_covector_is_equal_in_all_original_chart_labels
    (A:ActualSpatialMetricAtlas B) (ξ:B→SpaceModel→Tangent) (cov:ActualRecoveryGenuineSpatialCovector A ξ)
    (i j x:B) (ix:x∈(A.chart i).source) (jx:x∈(A.chart j).source):
    let Q:=fun q:B=>Matrix.trace ((A.metric q (A.chart q x))⁻¹*actualRecoveryRankOneCovector (ξ q (A.chart q x)))
    Q i=Q j:=by
  intro Q
  let J:=actualNativeSpatialJacobian (A.transition i j) (A.chart i x)
  let v:=A.chart j x
  let z:=A.chart i x
  have turn:=A.transition_reads (q:=j) ix
  have m:=A.metricTransition i j x ⟨ix,jx⟩
  change A.metric i z=J.transpose*A.metric j (A.transition i j z)*J at m
  rw [turn] at m
  have deti:=A.metricPositive i z ((A.chart i).map_source ix)
  have detj:=A.metricPositive j v ((A.chart j).map_source jx)
  have uj:IsUnit J.det:=by
    have e:=congrArg Matrix.det m
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at e
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [h,zero_mul,mul_zero] at e
    exact deti.ne' e
  have pull:=cov i j x ⟨ix,jx⟩
  change ξ i z=J.transpose.mulVec (ξ j v) at pull
  change Matrix.trace ((A.metric i z)⁻¹*actualRecoveryRankOneCovector (ξ i z))=Matrix.trace ((A.metric j v)⁻¹*actualRecoveryRankOneCovector (ξ j v))
  rw [m,pull,actual_recovery_rank_one_covector_natural]
  exact actual_spatial_ricci_scalar_contraction_of_metric_pull (A.metric j v) J _ uj (isUnit_iff_ne_zero.mpr detj.ne')

def knActualIntrinsicGraphLapse (A:ActualSpatialMetricAtlas B) (σ:B→M) (G:MetricField M) (T:(x:M)→TVec x) (x:B):ℝ:=
  let ξ:=knActualOriginalSectionCovector A σ (fun y=>G y (T y)) x (A.chart x x)
  Real.sqrt (Matrix.trace ((A.metric x (A.chart x x))⁻¹*actualRecoveryRankOneCovector ξ)-G (σ x) (T (σ x)) (T (σ x)))

theorem kn_actual_the_physical_spacelike_Gauss_block_fixes_the_intrinsic_lapse_from_its_actual_mixed_row_and_Killing_square
    (g:Cov2) (y:SpaceTimeModel) (conn:MetricConnectionAt g y) (lor:(g y).det<0) (sy:(g y).transpose=g y):
    let h:=restMassPhysicalSpatialBlock g y
    let ξ:=fun i:Ix3=>g y 0 i.succ
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    Real.sqrt (Matrix.trace (h⁻¹*actualRecoveryRankOneCovector ξ)-g y 0 0)=restMassTrueGraphLapse g y:=by
  intro h ξ pos
  let X:=actualRecoveryTrueProductShift g y
  let N:=restMassTrueGraphLapse g y
  have hs:∀i j,h i j=h j i:=fun i j=>congrArg (fun G:FourMatrix=>G j.succ i.succ) sy
  have low:ξ=h.mulVec X.ofLp:=funext fun j=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node g y conn lor sy pos j
  have raise:h⁻¹.mulVec ξ=X.ofLp:=by
    rw [low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h hs pos),Matrix.one_mulVec]
  have pc:Matrix.trace (h⁻¹*actualRecoveryRankOneCovector ξ)=endMatrixPair h X X:=by
    have x:Matrix.trace (h⁻¹*actualRecoveryRankOneCovector ξ)=∑i:Ix3,(h⁻¹.mulVec ξ i)*ξ i:=by
      change (∑i:Ix3,∑j:Ix3,h⁻¹ i j*(ξ j*ξ i))=_
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [x,raise,low]
    change (∑i:Ix3,X i*(∑j:Ix3,h i j*X j))=∑i:Ix3,∑j:Ix3,h i j*X i*X j
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  have b:=actual_recovery_forward_true_product_same_registered_metric_all_vectors g y conn lor sy pos (eAxis 0) (eAxis 0)
  change chartB g y (eAxis 0) (eAxis 0)= -(N^2)*(eAxis 0) 0*(eAxis 0) 0+
    endMatrixPair h (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • X) (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • X) at b
  have tt:(eAxis 0) 0=(1:ℝ):=by simp [eAxis]
  have sp:actualRecoveryTrueSpatialPart (eAxis 0)=0:=by
    ext i
    simp [actualRecoveryTrueSpatialPart,eAxis]
  simp only [chartB_axes,sp,tt,one_smul,zero_add,mul_one] at b
  have npos:0≤N:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  have v:Matrix.trace (h⁻¹*actualRecoveryRankOneCovector ξ)-g y 0 0=N^2:=by rw [pc];linarith only [b]
  rw [v,Real.sqrt_sq npos]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physical_spacelike_Gauss_block_fixes_the_intrinsic_lapse_from_its_actual_mixed_row_and_Killing_square
