import TOD6_HORIZON_ACTUAL_ORDINARY_OWN_SMOOTH_SIGNED_BOUNDARY_R5
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Ordinary future and past cuts use the exact scalar constraint from
their own actual smooth box. Time reversal changes the written box,
not the original exterior side being tested. -/
theorem original_visible_past_ordinary_signed_constraint_on_its_own_box
    {p : M} (hp : p ∈ H.HminusClosed)
    (hVis : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd) :
    let H' := H.horizonTimeReverse
    let z := extChartAt STModel p p
    ∃ V : Set M, ∃ D : H'.ActualHorizonGraphBox p V,
      IsOpen V ∧ p ∈ V ∧ D.OriginalSmoothPhysicalHorizon ∧
      ∃ f : SpaceTimeModel → ℝ, f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧
        fderiv ℝ f z = -originalCornerAmbientConormal ((fluxBoxFrame 1 (by norm_num)).trans D.L)
          (fderiv ℝ D.b 0) ∧
        (∀ᶠ q in 𝓝 p, q ∈ H.outside ↔ 0 < f (extChartAt STModel p q)) := by
  intro H' z
  obtain ⟨V,hV,hpV,D,hD⟩ := H.original_past_horizon_smooth_physical_rigidity hp hVis
  obtain ⟨f,hf,hC,hDer,hSign⟩ := D.actual_ordinary_own_smooth_horizon_signed_boundary hD
  have hEq : H'.outside = H.outside := H.horizonTimeReverse_outside
  exact ⟨V,D,hV,hpV,hD,f,hf,hC,hDer,hEq ▸ hSign⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_visible_past_ordinary_signed_constraint_on_its_own_box
