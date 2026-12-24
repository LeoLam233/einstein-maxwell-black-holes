import NULL_AREA_ACTUAL_LIMIT_INTEGRAL
import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY
import TOD6_ACTUAL_WAVE_INTEGRABLE_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Pass exactly the true normalized test wave from finite actual
sphere past sets to the original saturated-end past. -/
theorem actualNullAreaDistribution_limit_cap {R : ℝ} (hR : H.R < R)
    (a : ActualEndUnitSphere) {φ : M → ℝ}
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ) {C : ℝ}
    (bound : ∀ n : ℕ, H.actualNullAreaDistribution (H.spherePast hR (n:ℝ)) φ ∈ Icc (0:ℝ) C) :
    H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ ∈ Icc (0:ℝ) C :=
  H.actualLimitingPast_integral_cap hR a H.actualLorentzVolume (H.actualNullAreaWave φ)
    (H.actualNullAreaWave_integrable hφ hK).integrableOn bound

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_limit_cap
