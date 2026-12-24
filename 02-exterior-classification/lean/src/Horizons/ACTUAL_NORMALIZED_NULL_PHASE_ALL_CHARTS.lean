import TOD6_HORIZON_ACTUAL_AUX_NULL_METRIC_PHYSICAL_RECHART
import TOD6_HORIZON_ACTUAL_NULL_NORMALIZED_WRITTEN_RECHART_R2
import TOD6_HORIZON_ACTUAL_UNIT_AUX_NULL_SPRAY_SMOOTH_R6

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- No global product topology is imposed on bare tangent labels.
Normalized evolution is read in each original chart at the event. -/
def ClassificationInput.OriginalNormalizedNullAt
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (c : ℝ → M × SpaceTimeModel) (t : ℝ) : Prop :=
  ContinuousAt (Prod.fst ∘ c) t ∧ ∀ p, (c t).1 ∈ (extChartAt STModel p).source →
    HasDerivAt (phaseIn p ∘ c)
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
        (phaseIn p (c t))) t

theorem ClassificationInput.original_normalized_null_at_change_charts
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (c : ℝ → M × SpaceTimeModel) (t : ℝ) (p : M)
    (hC : ContinuousAt (Prod.fst ∘ c) t)
    (hp : (c t).1 ∈ (extChartAt STModel p).source)
    (hDiff : ∀ j, (c t).1 ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O j) (phaseIn j (c t)).1)
    (hSym : ∀ j u v, H.originalAuxiliaryNullMetric O j (phaseIn j (c t)).1 u v =
      H.originalAuxiliaryNullMetric O j (phaseIn j (c t)).1 v u)
    (hPos : 0 < H.originalAuxiliaryNullMetric O p (phaseIn p (c t)).1
      (phaseIn p (c t)).2 (phaseIn p (c t)).2)
    (h : HasDerivAt (phaseIn p ∘ c)
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
        (phaseIn p (c t))) t) :
    H.OriginalNormalizedNullAt O c t := by
  refine ⟨hC,?_⟩
  intro j hj
  let x := fun s => (phaseIn p (c s)).1
  let v := fun s => (phaseIn p (c s)).2
  let f := H.rechart p j
  let A := H.originalAuxiliaryNullMetric O p
  let A' := H.originalAuxiliaryNullMetric O j
  let G := coordTensor H.g p
  let G' := coordTensor H.g j
  have hTwo : ∀ᶠ s in 𝓝 t, (c s).1 ∈ (extChartAt STModel p).source ∧
      (c s).1 ∈ (extChartAt STModel j).source :=
    (hC.eventually ((isOpen_extChartAt_source p).eventually_mem hp)).and
      (hC.eventually ((isOpen_extChartAt_source j).eventually_mem hj))
  have hBase : f (x t) = (phaseIn j (c t)).1 := H.rechart_val hp j
  have hEq : (phaseIn j ∘ c) =ᶠ[𝓝 t]
      (fun s => (f (x s),fderiv ℝ f (x s) (v s))) := by
    filter_upwards [hTwo] with s hs
    exact Prod.ext (H.rechart_val hs.1 j).symm (H.rechart_deriv hs.1 hs.2 (c s).2).symm
  have hPhys : (fun s => A' (f (x s)) (fderiv ℝ f (x s) (v s)) (fderiv ℝ f (x s) (v s))) =ᶠ[𝓝 t]
      (fun s => A (x s) (v s) (v s)) := by
    filter_upwards [hTwo] with s hs
    exact H.original_auxiliary_null_metric_rechart O p j (c s).1 hs.1 hs.2 (v s) (v s)
  have hG : MetricConnectionAt G (x t) :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ ((extChartAt STModel p).map_source hp)
  have hG' : MetricConnectionAt G' (f (x t)) := by
    rw [hBase]
    exact actualMetricConnectionAt H.g H.g_smooth H.lorentz j _ ((extChartAt STModel j).map_source hj)
  have hDiff' : DifferentiableAt ℝ A' (f (x t)) := by
    rw [hBase]
    exact hDiff j hj
  have hSym' (u w : SpaceTimeModel) : A' (f (x t)) u w = A' (f (x t)) w u := by
    rw [hBase]
    exact hSym j u w
  obtain ⟨hY,hW⟩ := horizon_normalized_null_written_rechart G G' A A' f x v t
    (H.rechart_iso hp hj).smooth (H.rechart_connection hp hj)
    hG hG' (hDiff p hp) hDiff' (hSym p) hSym' hPos h.fst h.snd hPhys
  have hNew := (hY.prodMk hW).congr_of_eventuallyEq hEq
  have h₀ := hEq.self_of_nhds
  change HasDerivAt (phaseIn j ∘ c)
    (horizonNullNormalizedField G' A' ((phaseIn j ∘ c) t)) t
  rw [h₀]
  exact hNew

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normalized_null_at_change_charts