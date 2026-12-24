import integration_tod3.RecoveryActualElectricNormTrueChart
import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! The C30R end condition h→dρ²+dΩ², E→dρ is a frame condition,
not a prescribed value of the intrinsic norm. Along even one
nonpolar original end ray, in any moving nonsingular frame where
the metric tends to I and the covector tends to its radial leg, the
actual physical electric norm tends to 1. There is no hypothesis
on the sign, convergence, or boundedness of the frames themselves. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem kn_actual_moving_original_cylindrical_end_frames_force_unit_physical_electric_energy
    (G J:ℕ→SpinRealMatrix) (E:ℕ→Tangent) (detG:∀n,IsUnit (G n).det) (detJ:∀n,IsUnit (J n).det)
    (g:∀i j:Ix3,Tendsto (fun n=>((J n).transpose*G n*J n) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)))
    (e:∀i:Ix3,Tendsto (fun n=>(J n).transpose.mulVec (E n) i) atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i))):
    Tendsto (fun n=>Matrix.trace ((G n)⁻¹*actualRecoveryRankOneCovector (E n))) atTop (𝓝 1) := by
  let H:=fun n=>(J n).transpose*G n*J n
  let p:=fun n=>(J n).transpose.mulVec (E n)
  let v:Ix3→ℝ:=Pi.single 0 1
  have H0:Tendsto H atTop (𝓝 (1:SpinRealMatrix)):=tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (g i))
  let room:Set SpinRealMatrix:={x|x.det≠0}
  have entry (a b:Ix3):ContDiff ℝ ∞ (fun x:SpinRealMatrix=>x a b):=by fun_prop
  have det:ContDiff ℝ ∞ (fun x:SpinRealMatrix=>x.det):=contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>(entry i j).contDiffOn))
  have op:IsOpen room:=isOpen_ne_fun det.continuous continuous_const
  have one:(1:SpinRealMatrix)∈room:=by simp [room]
  have Inv (a b:Ix3):Tendsto (fun n=>(H n)⁻¹ a b) atTop (𝓝 ((1:SpinRealMatrix) a b)):=by
    have cf:=actualMatrix_inverse_coefficient_contDiffOn room id (fun i j=>(entry i j).contDiffOn) (fun _ h=>h) a b
    have I:=((cf.contDiffAt (op.mem_nhds one)).continuousAt.tendsto).comp H0
    have inv:(1:SpinRealMatrix)⁻¹=1:=by simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    change Tendsto (fun n=>(H n)⁻¹ a b) atTop (𝓝 (((1:SpinRealMatrix)⁻¹) a b)) at I
    rw [inv] at I
    exact I
  have test:Tendsto (fun n=>∑a:Ix3,∑b:Ix3,(H n)⁻¹ a b*(p n b*p n a)) atTop
      (𝓝 (∑a:Ix3,∑b:Ix3,(1:SpinRealMatrix) a b*(v b*v a))):=by
    exact tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun b _=>(Inv a b).mul ((e b).mul (e a))))
  have val:(∑a:Ix3,∑b:Ix3,(1:SpinRealMatrix) a b*(v b*v a))=1:=by
    simp [v,Pi.single_apply,Matrix.one_apply]
  rw [val] at test
  have equal (n:ℕ):Matrix.trace ((G n)⁻¹*actualRecoveryRankOneCovector (E n))=
      ∑a:Ix3,∑b:Ix3,(H n)⁻¹ a b*(p n b*p n a):=by
    rw [←actual_spatial_ricci_scalar_contraction_of_metric_pull (G n) (J n) (actualRecoveryRankOneCovector (E n)) (detJ n) (detG n),
      ←actual_recovery_rank_one_covector_natural]
    rfl
  exact (tendsto_congr' (Eventually.of_forall equal)).mpr test

theorem kn_actual_original_atlas_end_metric_and_electric_radial_readings_calibrate_the_Hessian_cone
    {B:Type*} [TopologicalSpace B] (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (escape:ℕ→B)
    (J:ℕ→SpinRealMatrix) (det:∀n,IsUnit (J n).det):
    let G:=fun n=>A.metric (escape n) (A.chart (escape n) (escape n))
    let E:=fun n=>actualRecoveryLogDifferentialAxis (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))
    (∀i j:Ix3,Tendsto (fun n=>((J n).transpose*G n*J n) i j) atTop (𝓝 ((1:SpinRealMatrix) i j))) →
    (∀i:Ix3,Tendsto (fun n=>(J n).transpose.mulVec (E n) i) atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i))) →
    Tendsto (fun n=>actualRecoveryElectricNormSquared (A.metric (escape n)) (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))) atTop (𝓝 1) := by
  intro G E gram rad
  have gd (n:ℕ):IsUnit (G n).det:=isUnit_iff_ne_zero.mpr (A.metricPositive _ _ ((A.chart _).map_source (A.memSource _))).ne'
  have lim:=kn_actual_moving_original_cylindrical_end_frames_force_unit_physical_electric_energy G J E gd det gram rad
  exact (tendsto_congr' (Eventually.of_forall (fun n=>actual_recovery_electric_norm_reads_same_inverse_trace _ _ _))).mpr lim

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_atlas_end_metric_and_electric_radial_readings_calibrate_the_Hessian_cone
