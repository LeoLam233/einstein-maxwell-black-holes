import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_AUXILIARY_NORMALIZED_NULL_ACCELERATION_COEFFICIENT_IS_THE_SAME_REAL_NUMBER_ACROSS_EVERY_GENUINE_CONNECTION_RECHART
import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS
import TOD6_HORIZON_ACTUAL_AUX_METRIC_REGULAR_AT_EDGE
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_original_native_unit_null_clock_reads_one_physical_nonaffinity_in_any_two_original_charts
    (H:ClassificationInput (M:=M) (S:=S)) (O:(x:M)→TVec x)
    (c:ℝ→M×SpaceTimeModel) (t:ℝ) (hN:H.OriginalNormalizedNullAt O c t)
    (p j:M) (hp:(c t).1∈(extChartAt STModel p).source) (hj:(c t).1∈(extChartAt STModel j).source)
    (hDiff:∀ i:M,(c t).1∈(extChartAt STModel i).source →
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O i) (phaseIn i (c t)).1)
    (hPos:0<H.originalAuxiliaryNullMetric O p (phaseIn p (c t)).1 (phaseIn p (c t)).2 (phaseIn p (c t)).2) :
    horizonNullAuxiliarySpeedCorrection (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
      (phaseIn p (c t)).1 (phaseIn p (c t)).2=
    horizonNullAuxiliarySpeedCorrection (coordTensor H.g j) (H.originalAuxiliaryNullMetric O j)
      (phaseIn j (c t)).1 (phaseIn j (c t)).2 := by
  have hSym (j:M) (u w:SpaceTimeModel) :
      H.originalAuxiliaryNullMetric O j (phaseIn j (c t)).1 u w=H.originalAuxiliaryNullMetric O j (phaseIn j (c t)).1 w u :=
    H.original_auxiliary_metric_always_symmetric O j (phaseIn j (c t)).1 u w
  let x := fun s => (phaseIn p (c s)).1
  let v := fun s => (phaseIn p (c s)).2
  let f := H.rechart p j
  let A := H.originalAuxiliaryNullMetric O p
  let A' := H.originalAuxiliaryNullMetric O j
  let G := coordTensor H.g p
  let G' := coordTensor H.g j
  have hTwo : ∀ᶠ s in 𝓝 t, (c s).1 ∈ (extChartAt STModel p).source ∧
      (c s).1 ∈ (extChartAt STModel j).source :=
    (hN.1.eventually ((isOpen_extChartAt_source p).eventually_mem hp)).and
      (hN.1.eventually ((isOpen_extChartAt_source j).eventually_mem hj))
  have hBase : f (x t) = (phaseIn j (c t)).1 := H.rechart_val hp j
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
  have he:=H.rechart_deriv hp hj (c t).2
  have hOld:=hN.2 p hp
  have heq:=other_end_actual_auxiliary_normalized_connection_coefficient_itself_survives_original_second_order_coordinate_changes G G' A A' f x v t (H.rechart_iso hp hj).smooth (H.rechart_connection hp hj)
    hG hG' (hDiff p hp) hDiff' (hSym p) hSym' hPos hOld.fst hOld.snd hPhys
  change horizonNullAuxiliarySpeedCorrection G A (x t) (v t)=
    horizonNullAuxiliarySpeedCorrection G' A' (f (x t)) (fderiv ℝ f (x t) (v t)) at heq
  have hV : fderiv ℝ f (x t) (v t)=(phaseIn j (c t)).2 := he
  rw [hBase,hV] at heq
  exact heq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_native_unit_null_clock_reads_one_physical_nonaffinity_in_any_two_original_charts
