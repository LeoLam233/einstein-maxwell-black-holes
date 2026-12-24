import TOD6_ACTUAL_FINITE_DISTRIBUTION_CAP
import TOD6_ACTUAL_DISTRIBUTION_LIMIT_CAP

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- C30R's limiting true wave distribution satisfies the original
area cap, by the original exhaustion of the stationary past and
dominated convergence in the same physical volume. -/
theorem actualNullAreaDistribution_limit_cap_of_sphere {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ H.rayRegion R) (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ ∈
      Icc (0:ℝ) ((H.actualSphereArea hs a₀) univ).toReal :=
  H.actualNullAreaDistribution_limit_cap hR a₀ hφ hK
    (fun n => H.actualNullAreaDistribution_finite_cap (x₀:=x₀) (hR:=hR) (t:=(n:ℝ))
      hs a₀ hU hφ hK hSupp hRange)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_limit_cap_of_sphere
