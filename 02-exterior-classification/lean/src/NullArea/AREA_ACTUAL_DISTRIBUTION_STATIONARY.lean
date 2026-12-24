import NULL_AREA_ACTUAL_WAVE_GLOBAL
import NULL_AREA_ACTUAL_LIMIT_PAST_INTEGRAL_STATIONARY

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

/-- C30R's scalar-tested wave distribution, with the real Lorentzian
volume and no artificial choice of a measure on the null sheet. -/
def actualNullAreaDistribution (Q : Set M) (φ : M → ℝ) : ℝ :=
  ∫ x in Q, H.actualNullAreaWave φ x ∂H.actualLorentzVolume

/-- The actual limiting distribution is invariant by the very same
stationary flow occurring in the original hypothesis. -/
theorem actualNullAreaDistribution_limit_stationary {φ : M → ℝ}
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (t : ℝ) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    H.actualNullAreaDistribution P (φ ∘ H.flow.eval t) =
      H.actualNullAreaDistribution P φ := by
  dsimp only [actualNullAreaDistribution]
  have hEq : H.actualNullAreaWave (φ ∘ H.flow.eval t) =
      H.actualNullAreaWave φ ∘ H.flow.eval t :=
    funext (H.actualNullAreaWave_stationary hφ t)
  rw [hEq]
  exact H.actualLimitingPast_setIntegral_stationary t (H.actualNullAreaWave φ)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_limit_stationary
