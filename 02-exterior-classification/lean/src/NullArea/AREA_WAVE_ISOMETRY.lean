import NULL_AREA_GRADIENT_ISOMETRY_R4
import NULL_AREA_PHYSICAL_DIVERGENCE_RECHART_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The exact scalar tested in the original past-set flux, in any
written smooth metric chart. -/
def nullAreaChartWave (G : Cov2) (φ : SpaceTimeModel → ℝ) (x : SpaceTimeModel) : ℝ :=
  chartVectorDivergence G (chartGradient G φ) x

/-- Combining naturality of the original gradient with
Levi-Civita divergence conjugacy proves naturality of the tested
scalar under the same stationary isometry or physical rechart. -/
theorem nullAreaChartWave_isometry {G G' : Cov2}
    {F : SpaceTimeModel → SpaceTimeModel} {φ φ' : SpaceTimeModel → ℝ}
    {z : SpaceTimeModel} (hF : ContDiffAt ℝ (1+1) F z)
    (hConn : ConnectionMap G G' F z)
    (hG : DifferentiableAt ℝ (chartGradient G φ) z)
    (hG' : DifferentiableAt ℝ (chartGradient G' φ') (F z))
    (J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (hJ : J.toContinuousLinearMap = fderiv ℝ F z)
    (hlocal : ∀ᶠ x in 𝓝 z,
      WrittenIsometryAt G G' F x ∧
      DifferentiableAt ℝ φ' (F x) ∧ φ' ∘ F =ᶠ[𝓝 x] φ ∧
      IsUnit (G x).det ∧ IsUnit (G' (F x)).det ∧ Surjective (fderiv ℝ F x) ∧
      (∀ u v : SpaceTimeModel,
        (∀ w : SpaceTimeModel, chartB G' (F x) w u = chartB G' (F x) w v) → u = v)) :
    nullAreaChartWave G' φ' (F z) = nullAreaChartWave G φ z := by
  have hGrad : chartGradient G' φ' ∘ F =ᶠ[𝓝 z]
      (fun x => fderiv ℝ F x (chartGradient G φ x)) := by
    filter_upwards [hlocal] with x hx
    rcases hx with ⟨hi,hφ,hRead,hg,hg',hs,hn⟩
    exact chartGradient_isometry hi hφ hRead hg hg' hs hn
  exact chartVectorDivergence_rechart hF hConn hG hG' hGrad J hJ

end
end EMClassification
#print axioms EMClassification.nullAreaChartWave_isometry
