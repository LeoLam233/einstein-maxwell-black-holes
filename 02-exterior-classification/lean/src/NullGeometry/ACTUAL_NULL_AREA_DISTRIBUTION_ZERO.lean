import TOD6_ACTUAL_RECURRENT_HORIZON_NOT_AREA_SUPPORT
import TOD6_ACTUAL_NULL_AREA_ESCAPING_RETURN_R8

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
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

/-- The actual area distribution on a genuine open ray region is
zero: nonzero mass gives a recurrent horizon support point,
which the physical graph contact argument excludes. -/
theorem actualNullAreaDistribution_zero_on_open_ray_region
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ H.rayRegion R) :
    H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0 := by
  by_contra hn
  obtain ⟨p,hp,N,hN,hRec,_⟩ :=
    H.actualNullArea_nonzero_has_escaping_return (x₀:=x₀) (hR:=hR) hs a₀ hU hφ hK hS hn
  exact H.actual_recurrent_horizon_not_nullAreaSupport (x₀:=x₀) xFar hFar
    (hR:=hR) hs a₀ hU hp.2 hp.1.1 hp.1.1.1 (fun n => (N n : ℝ))
    (recurrence_times_tendsto_atTop hN) hRec hp.1

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_zero_on_open_ray_region
