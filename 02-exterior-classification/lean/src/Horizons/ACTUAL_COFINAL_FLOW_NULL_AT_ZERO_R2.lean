import TOD6_HORIZON_ACTUAL_COFINAL_FLOW_ACTUAL_WRITTEN_JET_R2
import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every local written representative of the same tail flow reads
as a normalized physical null jet in all original overlapping
charts. In particular its ambient base path is genuinely continuous. -/
theorem ClassificationInput.original_horizon_cofinal_flow_actual_null_at_zero
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (c : ℝ → OriginalHorizonPhase M)
    (φ : StationaryFlow (horizonActualOneSidedPhaseTail c))
    (hφ : ∀ s x, HorizonActualCofinalShift c s x.val (φ.eval s x).val)
    (p : M) (x : horizonActualOneSidedPhaseTail c)
    (hp : x.val.raw.1 ∈ (extChartAt STModel p).source)
    (hDiff : ∀ j, x.val.raw.1 ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O j) (phaseIn j x.val.raw).1)
    (hSym : ∀ j u v, H.originalAuxiliaryNullMetric O j (phaseIn j x.val.raw).1 u v =
      H.originalAuxiliaryNullMetric O j (phaseIn j x.val.raw).1 v u)
    (hPos : 0 < H.originalAuxiliaryNullMetric O p (phaseIn p x.val.raw).1 (phaseIn p x.val.raw).2 (phaseIn p x.val.raw).2)
    (τ : ℝ) (hτ : 0 < τ) (f : ℝ → GeodesicState)
    (hRoom : ∀ s ∈ Ioo (-τ) τ, (f s).1 ∈ (extChartAt STModel p).target)
    (hJet : ∀ s ∈ Ioo (-τ) τ, HasDerivAt f
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) (f s)) s)
    (hMatch : ∀ s ∈ Ioo (-τ) τ, HorizonActualCofinalShift c s x.val ⟨phaseOut p (f s)⟩) :
    H.OriginalNormalizedNullAt O (fun t => (φ.eval t x).val.raw) 0 := by
  let _ : T2Space (OriginalHorizonPhase M) := H.original_horizon_phase_t2
  have h0 : (0:ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hAgree : ∀ᶠ s in 𝓝 (0:ℝ), (φ.eval s x).val = ⟨phaseOut p (f s)⟩ := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with s hs
    exact (hφ s x).unique x.property (hMatch s hs)
  have hB : ContinuousAt (fun s => (phaseOut p (f s)).1) 0 := by
    have hw := (original_horizon_phase_chart_write_continuousAt p (f 0) (hRoom 0 h0)).comp
      (hJet 0 h0).continuousAt
    have hb : ContinuousAt (fun q : OriginalHorizonPhase M => q.raw.1)
        (⟨phaseOut p (f 0)⟩ : OriginalHorizonPhase M) :=
      original_horizon_phase_base_continuous.continuousAt
    exact ContinuousAt.comp (f := fun s => (⟨phaseOut p (f s)⟩ : OriginalHorizonPhase M)) hb hw
  have hBase : ContinuousAt (Prod.fst ∘ fun t => (φ.eval t x).val.raw) 0 :=
    hB.congr (hAgree.mono (fun s hs => (congrArg (fun q : OriginalHorizonPhase M => q.raw.1) hs).symm))
  refine H.original_normalized_null_at_change_charts O _ 0 p hBase ?_ ?_ ?_ ?_ ?_
  · simpa only [φ.zero] using hp
  · simpa only [φ.zero] using hDiff
  · simpa only [φ.zero] using hSym
  · simpa only [φ.zero] using hPos
  · simpa only [φ.zero,Function.comp_def] using H.original_horizon_cofinal_flow_actual_written_jet O c φ hφ p x τ hτ f hRoom hJet hMatch

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_cofinal_flow_actual_null_at_zero
