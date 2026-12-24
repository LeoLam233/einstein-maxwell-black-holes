import TOD6_HORIZON_ACTUAL_UNIT_NULL_NO_FIRST_CHART_EXIT_WITHIN_R2
import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS

open Set Filter Function Metric
open scoped Topology Manifold NNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true short written solution starting from the same actual
phase equals the original normalized trajectory throughout its
comparison interval, not just until an assumed chart exit. -/
theorem ClassificationInput.original_normalized_short_written_comparison
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (p : M) (c : ℝ → M × SpaceTimeModel) (w : ℝ → GeodesicState)
    {a b t : ℝ} (ht : t ∈ Icc a b) (U : Set ℝ) (hU : IsOpen U) (hI : Icc a b ⊆ U)
    (V : Set GeodesicState) (hV : IsOpen V)
    (hRoom : ∀ q ∈ V, q.1 ∈ (extChartAt STModel p).target)
    (K : ℝ≥0) (hLip : LipschitzOnWith K
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)) V)
    (hc : ∀ r ∈ Icc a b, H.OriginalNormalizedNullAt O c r)
    (hw : ∀ r ∈ U, w r ∈ V ∧ HasDerivAt w
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) (w r)) r)
    (hSame : c t = phaseOut p (w t)) :
    EqOn c (phaseOut p ∘ w) (Icc a b) := by
  let d := phaseOut p ∘ w
  let e := extChartAt STModel p
  let A := H.originalAuxiliaryNullMetric O p
  let F := horizonNullNormalizedField (coordTensor H.g p) A
  have hInj : InjOn (phaseIn p) (Prod.fst ⁻¹' e.source) := by
    intro x hx y hy h
    exact ((phaseOut_in p hx).symm.trans (congrArg (phaseOut p) h)).trans (phaseOut_in p hy)
  have hC : ContinuousOn (Prod.fst ∘ c) (Icc a b) := fun s hs => (hc s hs).1.continuousWithinAt
  have hW (r : ℝ) (hr : r ∈ U) : (w r).1 ∈ e.target := hRoom (w r) (hw r hr).1
  have hD : ContinuousOn (Prod.fst ∘ d) (Icc a b) := by
    have hCont : ContinuousOn (fun r => (w r).1) (Icc a b) :=
      fun r hr => (hw r (hI hr)).2.continuousAt.fst.continuousWithinAt
    exact (continuousOn_extChartAt_symm p).comp hCont (fun r hr => hW r (hI hr))
  have hD' (r : ℝ) (hr : r ∈ Icc a b) :
      (d r).1 ∈ e.source ∧ (phaseIn p (d r)) ∈ V ∧
        HasDerivAt (phaseIn p ∘ d) (F (phaseIn p (d r))) r := by
    have hE : (phaseIn p ∘ d) =ᶠ[𝓝 r] w :=
      (hU.eventually_mem (hI hr)).mono (fun s hs => phaseIn_out p (hW s hs))
    have hS : phaseIn p (d r) = w r := hE.self_of_nhds
    have hDer := (hw r (hI hr)).2.congr_of_eventuallyEq hE
    exact ⟨e.map_target (hW r (hI hr)),hS.symm ▸ (hw r (hI hr)).1,
      by rw [hS]; exact hDer⟩
  exact horizon_actual_phase_ODE_no_first_chart_exit_by_base_within Prod.fst (phaseIn p)
    e.source (isOpen_extChartAt_source p) hInj V hV F K hLip c d hC hD
    (fun s hs hsrc => (hc s hs).2 p hsrc) hD' ht hSame

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normalized_short_written_comparison