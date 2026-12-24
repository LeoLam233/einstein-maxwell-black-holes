import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_FLOW
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_HAUSDORFF
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The limiting flow is the actual written normalized geodesic
through its limit phase. Local time differentiability follows by
uniqueness of the original cofinal matching germ. -/
theorem ClassificationInput.original_horizon_cofinal_flow_actual_written_jet
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (c : ℝ → OriginalHorizonPhase M)
    (φ : StationaryFlow (horizonActualOneSidedPhaseTail c))
    (hφ : ∀ s x, HorizonActualCofinalShift c s x.val (φ.eval s x).val)
    (p : M) (x : horizonActualOneSidedPhaseTail c)
    (τ : ℝ) (hτ : 0 < τ) (f : ℝ → GeodesicState)
    (hRoom : ∀ s ∈ Ioo (-τ) τ, (f s).1 ∈ (extChartAt STModel p).target)
    (hJet : ∀ s ∈ Ioo (-τ) τ, HasDerivAt f
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) (f s)) s)
    (hMatch : ∀ s ∈ Ioo (-τ) τ, HorizonActualCofinalShift c s x.val ⟨phaseOut p (f s)⟩) :
    HasDerivAt (fun s => phaseIn p ((φ.eval s x).val.raw))
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
        (phaseIn p x.val.raw)) 0 := by
  let _ : T2Space (OriginalHorizonPhase M) := H.original_horizon_phase_t2
  have h0 : (0:ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hAgree (s : ℝ) (hs : s ∈ Ioo (-τ) τ) :
      (φ.eval s x).val = (⟨phaseOut p (f s)⟩ : OriginalHorizonPhase M) :=
    (hφ s x).unique x.property (hMatch s hs)
  have hEq : (fun s => phaseIn p ((φ.eval s x).val.raw)) =ᶠ[𝓝 (0:ℝ)] f := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with s hs
    rw [hAgree s hs]
    exact phaseIn_out p (hRoom s hs)
  have hF := (hJet 0 h0).congr_of_eventuallyEq hEq
  have hAt := hEq.self_of_nhds
  change phaseIn p (φ.eval 0 x).val.raw = f 0 at hAt
  rw [φ.zero x] at hAt
  simpa only [← hAt] using hF

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_cofinal_flow_actual_written_jet
