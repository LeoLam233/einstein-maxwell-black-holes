import NULL_AREA_ACTUAL_TEST_WRITE_R2
import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_AFFINE_WRITTEN_ISOMETRY
import NULL_AREA_GRADIENT_CONTDIFF_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The compact cutoff field is literally w times the original
metric gradient in the affine graph box, with no independently
postulated differentiability of that field. -/
theorem nullArea_actual_affineGradient_contDiffAt
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (p : M) (z₀ z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hz : z₀+L z ∈ (extChartAt STModel p).target) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let X := (extChartAt STModel p).symm ∘ (fun x => z₀+L x)
    ContDiffAt ℝ 1 (chartGradient G (φ ∘ X)) z := by
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let F := fun x : SpaceTimeModel => z₀+L x
  let ψ := φ ∘ (extChartAt STModel p).symm
  have hD : (G z).det ≠ 0 := (nullArea_affineMetric_det_negative (coordTensor g p) z₀ z L
    (actualWritten_lorentz_det_negative g hLor p hz)).ne
  have hG := nullArea_actual_affineMetric_contDiffAt g hg p z₀ z L hz
  have hF : ContDiffAt ℝ (1+1) F z := contDiffAt_const.add L.contDiff.contDiffAt
  have hψ : ContDiffAt ℝ (1+1) ψ (F z) := nullArea_actualTestWrite_smooth hφ p hz
  exact nullArea_chartGradient_contDiffAt G hG hD (hψ.comp z hF)

end
end EMClassification
#print axioms EMClassification.nullArea_actual_affineGradient_contDiffAt
