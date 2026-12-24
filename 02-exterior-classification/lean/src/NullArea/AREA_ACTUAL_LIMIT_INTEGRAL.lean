import NULL_AREA_ACTUAL_PAST_EXHAUSTION
import NULL_AREA_LIMIT_PAST

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Once the true finite-sphere distribution inequalities are paid,
the exact same tested integrand on the original saturated-end past
inherits the common area cap by dominated convergence. -/
theorem ClassificationInput.actualLimitingPast_integral_cap
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hR : H.R < R)
    (a : ActualEndUnitSphere) (μ : Measure M) (w : M → ℝ)
    (hw : IntegrableOn w (chronoPast H.g H.timeDirection H.saturatedEnd) μ)
    {C : ℝ} (bound : ∀ n : ℕ, (∫ x in H.spherePast hR (n:ℝ), w x ∂μ) ∈ Icc (0:ℝ) C) :
    (∫ x in chronoPast H.g H.timeDirection H.saturatedEnd, w x ∂μ) ∈ Icc (0:ℝ) C := by
  have he := H.spherePast_nat_exhaustion hR a
  rw [← he] at hw ⊢
  exact nullFlux_limit_past (fun n : ℕ => H.spherePast hR (n:ℝ))
    (fun n => (H.upperPast_open (range (H.sphereAt hR n))).measurableSet)
    ((H.spherePast_nondecreasing hR).comp (fun _ _ h => by exact_mod_cast h))
    w hw bound

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLimitingPast_integral_cap
