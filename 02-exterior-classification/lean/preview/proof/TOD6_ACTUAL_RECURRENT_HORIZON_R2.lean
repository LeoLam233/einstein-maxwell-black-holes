import TOD6_ACTUAL_LIMIT_DISTRIBUTION_CAP
import TOD6_ACTUAL_RECURRENT_POINT_R2
import TOD6_ACTUAL_RAY_REGION_STATIONARY
import TOD6_ACTUAL_SUPPORT_HORIZON_R2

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

/-- Exact C30R stationary recurrence output: a nonzero actual
limiting distribution forces a genuine recurrent horizon point. -/
theorem actualNullAreaSupport_recurrent_horizon {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    (hNonempty : let P := chronoPast H.g H.timeDirection H.saturatedEnd
      (H.actualNullAreaSupport P (H.rayRegion R)).Nonempty) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    ∃ x ∈ H.actualNullAreaSupport P (H.rayRegion R) ∩ H.HplusClosed,
    ∃ N : ℕ → ℕ, (∀ n, n < N n) ∧
      Tendsto (fun n => H.flow.eval (N n : ℝ) x) atTop (𝓝 x) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let U := H.rayRegion R
  obtain ⟨x,hx,N,hN,hRet⟩ := H.actualNullAreaSupport_recurrent_point hU
    (H.actual_rayRegion_stationary R)
    (fun φ hφ hK hS hRange =>
      H.actualNullAreaDistribution_limit_cap_of_sphere (x₀:=x₀) (hR:=hR) hs a₀ hU hφ hK hS hRange)
    hNonempty
  exact ⟨x,⟨hx,H.actualNullAreaSupport_subset_horizon hU hx⟩,N,hN,hRet⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_recurrent_horizon
