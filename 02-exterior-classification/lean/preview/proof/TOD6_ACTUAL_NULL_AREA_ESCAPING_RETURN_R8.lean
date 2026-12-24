import TOD6_ACTUAL_RECURRENT_HORIZON_R2
import TOD6_ACTUAL_RETURN_DERIVATIVE_NORM_ESCAPE_R8
import TOD6_ACTUAL_DISTRIBUTION_LOCALITY_R4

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

/-- Nonzero original null-area distribution produces actual exploding
return differentials at a recurrent point of its true support. -/
theorem actualNullArea_nonzero_has_escaping_return {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ H.rayRegion R)
    (hn : H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ ≠ 0) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    ∃ x ∈ H.actualNullAreaSupport P (H.rayRegion R) ∩ H.HplusClosed,
      ∃ N : ℕ → ℕ, (∀ n, n < N n) ∧
      Tendsto (fun n => H.flow.eval (N n : ℝ) x) atTop (𝓝 x) ∧
      Tendsto (fun n => ‖fderiv ℝ (H.stationWrite (N n : ℝ) x x) (extChartAt STModel x x)‖)
        atTop atTop := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let U := H.rayRegion R
  have hNE : (H.actualNullAreaSupport P U).Nonempty := by
    by_contra hn'
    apply hn
    exact H.actualNullAreaDistribution_eq_zero_of_offSupport hφ hK hS
      (Set.disjoint_left.mpr fun p _ hp => hn' ⟨p,hp⟩)
  obtain ⟨x,hx,N,hN,hT⟩ := H.actualNullAreaSupport_recurrent_horizon (x₀:=x₀)
    (hR:=hR) hs a₀ hU hNE
  have hI : x ∈ chronoFuture H.g H.timeDirection H.saturatedEnd := hx.1.1.1
  have hReal : Tendsto (fun n => (N n : ℝ)) atTop atTop := recurrence_times_tendsto_atTop hN
  exact ⟨x,hx,N,hN,hT,H.actual_horizon_return_derivative_norm_escape hx.2 hI hReal hT⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullArea_nonzero_has_escaping_return

