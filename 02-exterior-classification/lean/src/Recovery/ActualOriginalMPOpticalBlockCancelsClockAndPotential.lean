import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9
import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment

/-! Eliminate an arbitrary stationary clock and the actual MP potential
from the Schur block of the published metric on its exact punctured
exterior. This is the optical Gram, not the slice-induced metric. -/
namespace EMClassification.Tod3.Recovery
open Set Function StationaryRicci ChartCovariance Tod4 MPCenters ConverseGlue RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem actual_recovery_published_MP_metric_native_slots {k : ℕ} (P : MPCenters k)
    (y : SpaceTimeModel) (hy : y∈MPregion P) (u v : SpaceTimeModel) :
    let U := P.H (MPchartPoint P hy).2
    matrixBilinear (MPmatrix P false y) u v= -(U^2)⁻¹*u 0*v 0+U^2*(∑ a:Ix3,u a.succ*v a.succ) := by
  let x : P.actualMPExteriorOpen := ⟨y,(by change y∈(P.actualMPExteriorOpen:Set SpaceTimeModel);rwa [←P.mp_actual_published_region_is_same_native_Cartesian_exterior])⟩
  have h := P.actual_mp_manifold_ext_metric_bilinear x u v
  have g := (P.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors x).1
  change MPmatrix P false y=P.actualMPFullNativeMetric y at g
  rw [g]
  have r : matrixBilinear (P.actualMPFullNativeMetric y) u v=chartB P.actualMPFullNativeMetric y u v := by
    rw [chartB_eval]
    unfold matrixBilinear
    simp only [mul_assoc]
  rw [r]
  change chartB P.actualMPFullNativeMetric y u v = -(P.H (MPchartPoint P hy).2 ^ 2)⁻¹*u 0*v 0+_
  exact h.trans (by
    change -(P.H (MPchartPoint P hy).2)^(-2:ℤ)*u 0*v 0+_ = _
    simp only [zpow_neg,zpow_ofNat]
    rfl)

theorem actual_recovery_genuine_MP_optical_Gram_cancels_nonconstant_clock
    {k : ℕ} (P : MPCenters k) (y : SpaceTimeModel) (hy : y∈MPregion P)
    (L : Ix4→SpaceTimeModel) (c : ℝ) (time : L 0=c • eAxis 0) (i j : Ix3) :
    let g := fun a b=>matrixBilinear (MPmatrix P false y) (L a) (L b)
    (-(g 0 0))*g i.succ j.succ+g 0 i.succ*g 0 j.succ =
      c^2*(∑a:Ix3,L i.succ a.succ*L j.succ a.succ) := by
  let u := P.H (MPchartPoint P hy).2
  have h₀ : 0<u := by
    change 0<1+∑a,P.mass a/Real.sqrt _
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _=>div_nonneg (P.mass_pos a).le (Real.sqrt_nonneg _))
  let h := fun a b : Ix4=>actual_recovery_published_MP_metric_native_slots P y hy (L a) (L b)
  have t₀ : L 0 0=c := by rw [time];simp [eAxis]
  have tsp (a : Ix3) : L 0 a.succ=0 := by rw [time];simp [eAxis]
  change (-(matrixBilinear _ _ _))*matrixBilinear _ _ _+matrixBilinear _ _ _*matrixBilinear _ _ _=_
  rw [h 0 0,h i.succ j.succ,h 0 i.succ,h 0 j.succ]
  change (-(-((u^2)⁻¹)*(L 0 0)*(L 0 0)+u^2*∑a:Ix3,(L 0 a.succ)*(L 0 a.succ)))*_+_*_ = _
  simp only [t₀,tsp,zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  change (-(-(u^2)⁻¹*c*c))*(-(u^2)⁻¹*(L i.succ 0)*(L j.succ 0)+u^2*_) +
    (-(u^2)⁻¹*c*(L i.succ 0))*(-(u^2)⁻¹*c*(L j.succ 0))=_
  field_simp [h₀.ne']
  ring

#print axioms actual_recovery_published_MP_metric_native_slots
#print axioms actual_recovery_genuine_MP_optical_Gram_cancels_nonconstant_clock
end
end EMClassification.Tod3.Recovery