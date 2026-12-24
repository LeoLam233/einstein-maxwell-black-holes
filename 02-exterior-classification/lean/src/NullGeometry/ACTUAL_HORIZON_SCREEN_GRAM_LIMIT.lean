import TOD6_ACTUAL_HORIZON_COMPACT_BOOST_SUBSEQ_R3
import TOD6_ACTUAL_HORIZON_SCREEN_PAIRINGS_LIMIT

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

/-- An exactly normalized screen relation at all late physical
return indices gives the same null/spacelike/time Gram at the center. -/
theorem actual_horizon_screen_gram_limit (p : M)
    {z : ℕ → SpaceTimeModel} {z₀ : SpaceTimeModel}
    (hz₀ : z₀ ∈ (extChartAt STModel p).target) (hZ : Tendsto z atTop (𝓝 z₀))
    {T K U V : ℕ → SpaceTimeModel} {T₀ K₀ U₀ V₀ : SpaceTimeModel}
    (hT : Tendsto T atTop (𝓝 T₀)) (hK : Tendsto K atTop (𝓝 K₀))
    (hU : Tendsto U atTop (𝓝 U₀)) (hV : Tendsto V atTop (𝓝 V₀))
    (hG : ∀ᶠ n in atTop, HorizonScreenGram (chartB (coordTensor H.g p) (z n)) (T n) (K n) (U n) (V n)) :
    HorizonScreenGram (chartB (coordTensor H.g p) z₀) T₀ K₀ U₀ V₀ := by
  have hLim {a b : ℕ → SpaceTimeModel} {a₀ b₀ : SpaceTimeModel}
      (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) {c : ℝ}
      (he : ∀ᶠ n in atTop, chartB (coordTensor H.g p) (z n) (a n) (b n) = c) :
      chartB (coordTensor H.g p) z₀ a₀ b₀ = c := by
    have hh := H.actualWritten_chartB_eval_tendsto_filter p hz₀ hZ ha hb
    have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    exact tendsto_nhds_unique hh (hc.congr' (he.mono fun _ h => h.symm))
  exact ⟨hLim hK hK (hG.mono fun _ h => h.1),
    hLim hK hU (hG.mono fun _ h => h.2.1),
    hLim hK hV (hG.mono fun _ h => h.2.2.1),
    hLim hU hU (hG.mono fun _ h => h.2.2.2.1),
    hLim hV hV (hG.mono fun _ h => h.2.2.2.2.1),
    hLim hU hV (hG.mono fun _ h => h.2.2.2.2.2.1),
    hLim hT hK (hG.mono fun _ h => h.2.2.2.2.2.2)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_screen_gram_limit

