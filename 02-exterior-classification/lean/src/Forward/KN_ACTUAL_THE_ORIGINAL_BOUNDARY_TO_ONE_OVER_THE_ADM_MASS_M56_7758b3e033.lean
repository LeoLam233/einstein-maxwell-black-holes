import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_DISTINGUISHED_END_NORMALIZES_THE_TRUE_ELECTRIC_LENGTH_IN_ARBITRARY_MOVING_SOURCE_FRAMES_M35
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

theorem kn_actual_the_moving_raw_cylindrical_end_frames_preserve_the_true_ADM_mass_squared_in_the_metric_and_its_inverse_in_electric_energy
    (μ:ℝ) (mp:0<μ) (G J:ℕ→SpinRealMatrix) (E:ℕ→Tangent) (detG:∀n,IsUnit (G n).det) (detJ:∀n,IsUnit (J n).det)
    (g:∀i j:Ix3,Tendsto (fun n=>((J n).transpose*G n*J n) i j) atTop (𝓝 ((μ^2 • (1:SpinRealMatrix)) i j)))
    (e:∀i:Ix3,Tendsto (fun n=>(J n).transpose.mulVec (E n) i) atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i))):
    Tendsto (fun n=>Matrix.trace ((G n)⁻¹*actualRecoveryRankOneCovector (E n))) atTop (𝓝 (μ⁻¹^2)) := by
  let H:=fun n=>(J n).transpose*G n*J n
  let p:=fun n=>(J n).transpose.mulVec (E n)
  let v:Ix3→ℝ:=Pi.single 0 1
  have H0:Tendsto H atTop (𝓝 (μ^2 • (1:SpinRealMatrix))):=tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (g i))
  let room:Set SpinRealMatrix:={x|x.det≠0}
  have entry (a b:Ix3):ContDiff ℝ ∞ (fun x:SpinRealMatrix=>x a b):=by fun_prop
  have det:ContDiff ℝ ∞ (fun x:SpinRealMatrix=>x.det):=contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>(entry i j).contDiffOn))
  have op:IsOpen room:=isOpen_ne_fun det.continuous continuous_const
  have one:(μ^2 • (1:SpinRealMatrix))∈room:=by simp [room,mp.ne']
  have Inv (a b:Ix3):Tendsto (fun n=>(H n)⁻¹ a b) atTop (𝓝 ((μ⁻¹^2 • (1:SpinRealMatrix)) a b)):=by
    have cf:=actualMatrix_inverse_coefficient_contDiffOn room id (fun i j=>(entry i j).contDiffOn) (fun _ h=>h) a b
    have I:=((cf.contDiffAt (op.mem_nhds one)).continuousAt.tendsto).comp H0
    have inv:(1:SpinRealMatrix)⁻¹=1:=by simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    let d:=Units.mk0 (μ^2) (pow_ne_zero _ mp.ne')
    have si:=Matrix.inv_smul' (A:=(1:SpinRealMatrix)) d (by simp)
    change (μ^2 • (1:SpinRealMatrix))⁻¹=(μ^2)⁻¹ • (1:SpinRealMatrix)⁻¹ at si
    change Tendsto (fun n=>(H n)⁻¹ a b) atTop (𝓝 (((μ^2 • (1:SpinRealMatrix))⁻¹) a b)) at I
    rw [si,inv,←inv_pow] at I
    exact I
  have test:Tendsto (fun n=>∑a:Ix3,∑b:Ix3,(H n)⁻¹ a b*(p n b*p n a)) atTop
      (𝓝 (∑a:Ix3,∑b:Ix3,(μ⁻¹^2 • (1:SpinRealMatrix)) a b*(v b*v a))):=by
    exact tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun b _=>(Inv a b).mul ((e b).mul (e a))))
  have val:(∑a:Ix3,∑b:Ix3,(μ⁻¹^2 • (1:SpinRealMatrix)) a b*(v b*v a))=μ⁻¹^2:=by
    simp [v,Pi.single_apply,Matrix.one_apply]
  rw [val] at test
  have equal (n:ℕ):Matrix.trace ((G n)⁻¹*actualRecoveryRankOneCovector (E n))=
      ∑a:Ix3,∑b:Ix3,(H n)⁻¹ a b*(p n b*p n a):=by
    rw [←actual_spatial_ricci_scalar_contraction_of_metric_pull (G n) (J n) (actualRecoveryRankOneCovector (E n)) (detJ n) (detG n),
      ←actual_recovery_rank_one_covector_natural]
    rfl
  exact (tendsto_congr' (Eventually.of_forall equal)).mpr test

theorem kn_actual_original_unscaled_end_chart_calibrates_the_electric_length_to_inverse_mass_without_changing_the_original_input
    {B:Type*} [TopologicalSpace B] (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (escape:ℕ→B)
    (μ:ℝ) (mp:0<μ) (J:ℕ→SpinRealMatrix) (det:∀n,IsUnit (J n).det):
    let G:=fun n=>A.metric (escape n) (A.chart (escape n) (escape n))
    let E:=fun n=>actualRecoveryLogDifferentialAxis (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))
    (∀i j:Ix3,Tendsto (fun n=>((J n).transpose*G n*J n) i j) atTop (𝓝 ((μ^2 • (1:SpinRealMatrix)) i j))) →
    (∀i:Ix3,Tendsto (fun n=>(J n).transpose.mulVec (E n) i) atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i))) →
    Tendsto (fun n=>actualRecoveryElectricNormSquared (A.metric (escape n)) (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))) atTop (𝓝 (μ⁻¹^2)) := by
  intro G E gram rad
  have gd (n:ℕ):IsUnit (G n).det:=isUnit_iff_ne_zero.mpr (A.metricPositive _ _ ((A.chart _).map_source (A.memSource _))).ne'
  have lim:=kn_actual_the_moving_raw_cylindrical_end_frames_preserve_the_true_ADM_mass_squared_in_the_metric_and_its_inverse_in_electric_energy μ mp G J E gd det gram rad
  exact (tendsto_congr' (Eventually.of_forall (fun n=>actual_recovery_electric_norm_reads_same_inverse_trace _ _ _))).mpr lim


end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_unscaled_end_chart_calibrates_the_electric_length_to_inverse_mass_without_changing_the_original_input
