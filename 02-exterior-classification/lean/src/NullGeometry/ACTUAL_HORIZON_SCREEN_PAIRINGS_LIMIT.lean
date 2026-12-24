import TOD6_ACTUAL_WRITTEN_BILINEAR_FILTER

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Every original null/screen frame pairing passes to the limit
in the true returning metric, so the limiting screen block stays
positive and the longitudinal direction does not become zero. -/
theorem actual_horizon_screen_pairings_limit
    {ι : Type*} (p : M) {z : ℕ → SpaceTimeModel} {z₀ : SpaceTimeModel}
    (hz₀ : z₀ ∈ (extChartAt STModel p).target)
    (hZ : Tendsto z atTop (𝓝 z₀))
    (q : ℕ → ι → SpaceTimeModel) (q₀ : ι → SpaceTimeModel)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i)))
    (D : ι → ι → ℝ)
    (hM : ∀ᶠ n in atTop, ∀ i j,
      chartB (coordTensor H.g p) (z n) (q n i) (q n j) = D i j) :
    ∀ i j, chartB (coordTensor H.g p) z₀ (q₀ i) (q₀ j) = D i j := by
  intro i j
  have h := H.actualWritten_chartB_eval_tendsto_filter p hz₀ hZ (hq i) (hq j)
  have hC : Tendsto (fun _ : ℕ => D i j) atTop (𝓝 (D i j)) := tendsto_const_nhds
  exact tendsto_nhds_unique h (hC.congr' (hM.mono fun n hn => (hn i j).symm))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_screen_pairings_limit

