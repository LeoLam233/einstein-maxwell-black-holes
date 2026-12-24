import NULL_AREA_ACTUAL_WAVE_GLOBAL
import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_AFFINE_WRITTEN_ISOMETRY
import TOD6_CONNECTION_TORSION_ONLY

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
set_option maxHeartbeats 900000

/-- On a true affine graph box, the original globally defined
tested wave is exactly the wave of the actual written box metric,
not an additional chart-dependent scalar. -/
theorem actualNullAreaWave_affine {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (p : M) (z₀ z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hz : z₀+L z ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    let F := fun y : SpaceTimeModel => z₀+L y
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    H.actualNullAreaWave φ (e.symm (F z)) =
      nullAreaChartWave G ((φ ∘ e.symm) ∘ F) z := by
  let e := extChartAt STModel p
  let F := fun y : SpaceTimeModel => z₀+L y
  let B := coordTensor H.g p
  let G := nullFluxBoxMetric B z₀ L
  let ψ := φ ∘ e.symm
  have hF : ContDiff ℝ (1+1) F := contDiff_const.add L.contDiff
  have hJ (x : SpaceTimeModel) : fderiv ℝ F x = L.toContinuousLinearMap :=
    (L.toContinuousLinearMap.hasFDerivAt.const_add z₀).fderiv
  have hBsym : ∀ x i j, B x i j = B x j i := coordTensor_symm H.g H.lorentz p
  have hGsym : ∀ x i j, G x i j = G x j i := nullArea_affineMetric_symm B z₀ L hBsym
  have hT (C : Cov2) (hC : ∀ x i j, C x i j = C x j i) (x : SpaceTimeModel) :
      ∀ u v, chartGamma C x u v = chartGamma C x v u := by
    intro u v
    exact chartGamma_symm _ _ _ _ (fun i j k => by
      rw [show (fun y => C y i j) = (fun y => C y j i) from funext fun y => hC y i j])
  have hNear : ∀ᶠ y in 𝓝 z, F y ∈ e.target :=
    hF.continuous.continuousAt.eventually ((isOpen_extChartAt_target p).eventually_mem hz)
  have hGjet (y : SpaceTimeModel) (hy : F y ∈ e.target) : MetricJetAt G y :=
    fun i j => (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z₀ y L hy i j).differentiableAt
      (by decide)
  have hBdet (y : SpaceTimeModel) (hy : F y ∈ e.target) : (B (F y)).det ≠ 0 :=
    (actualWritten_lorentz_det_negative H.g H.lorentz p hy).ne
  have hGdet (y : SpaceTimeModel) (hy : F y ∈ e.target) : (G y).det ≠ 0 :=
    (nullArea_affineMetric_det_negative B z₀ y L
      (actualWritten_lorentz_det_negative H.g H.lorentz p hy)).ne
  have hND (y : SpaceTimeModel) (hy : F y ∈ e.target) (u v : SpaceTimeModel)
      (h : ∀ w, chartB B (F y) w u = chartB B (F y) w v) : u = v := by
    let x := e.symm (F y)
    have hx : x ∈ e.source := e.map_target hy
    apply H.chartNondegenerate p hx
    intro w
    change chartB B (e x) (chartForward p x w) u =
      chartB B (e x) (chartForward p x w) v
    rw [e.right_inv hy]
    exact h _
  have hS (y : SpaceTimeModel) : Surjective (fderiv ℝ F y) := by rw [hJ]; exact L.surjective
  have hi (y : SpaceTimeModel) : WrittenIsometryAt G B F y := nullArea_affine_writtenIsometry B z₀ y L
  have hBjet (y : SpaceTimeModel) (hy : F y ∈ e.target) : MetricJetAt B (F y) :=
    actualMetricJetAt H.g H.g_smooth p (F y) hy
  have hConn := nullArea_writtenIsometry_connection_map (hi z) (hGjet z hz) (hGdet z hz)
    (hBjet z hz) (hBdet z hz) (chartB_symm H.g H.lorentz p (F z))
    (hT G hGsym z) (hT B hBsym (F z)) (hS z) (hND z hz)
  have hTest (y : SpaceTimeModel) (hy : F y ∈ e.target) :
      ContDiffAt ℝ (1+1) ψ (F y) :=
    nullArea_actualTestWrite_smooth hφ p hy
  have hA := nullArea_chartGradient_differentiableAt G (hGjet z hz) (hGdet z hz)
    ((hTest z hz).comp z hF.contDiffAt)
  have hB' := nullArea_chartGradient_differentiableAt B (hBjet z hz) (hBdet z hz) (hTest z hz)
  have hIso := nullAreaChartWave_isometry (hi z).smooth hConn hA hB' L (hJ z).symm
    (show ∀ᶠ y in 𝓝 z, WrittenIsometryAt G B F y ∧
      DifferentiableAt ℝ ψ (F y) ∧ ψ ∘ F =ᶠ[𝓝 y] ψ ∘ F ∧
      IsUnit (G y).det ∧ IsUnit (B (F y)).det ∧ Surjective (fderiv ℝ F y) ∧
      (∀ u v, (∀ w, chartB B (F y) w u = chartB B (F y) w v) → u = v) from
      hNear.mono fun y hy => ⟨hi y,(hTest y hy).differentiableAt (by decide),Filter.EventuallyEq.rfl,
        isUnit_iff_ne_zero.mpr (hGdet y hy),isUnit_iff_ne_zero.mpr (hBdet y hy),hS y,hND y hy⟩)
  have hchart := H.actualNullAreaWave_chart hφ p (e.map_target hz)
  change H.actualNullAreaWave φ (e.symm (F z)) = _
  rw [hchart]
  change nullAreaChartWave B ψ (e (e.symm (F z))) = _
  rw [e.right_inv hz]
  exact hIso

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_affine
