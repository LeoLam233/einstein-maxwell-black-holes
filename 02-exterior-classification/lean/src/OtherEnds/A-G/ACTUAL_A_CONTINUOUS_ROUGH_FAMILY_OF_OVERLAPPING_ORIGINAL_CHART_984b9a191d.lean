import TOD6_OTHER_END_ACTUAL_ALONG_EACH_TRUE_COMPLETE_MARKED_GENERATOR_THE_RETURNED_POINT_AND_BOTH_TRANSPORTED_SCREEN_PHASES_VARY_CONTINUOUSLY_IN_THE_ORIGINAL_COMPACT_BUNDLE_TOPOLOGY_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem other_end_actual_a_true_vector_over_an_arbitrary_continuous_source_is_a_continuous_native_phase_from_its_own_chart_readings
    {P:Type*} [TopologicalSpace P] (β:P→M) (v:P→SpaceTimeModel) (hb:Continuous β)
    (hu:∀ t:P,ContinuousAt (fun s:P => chartForward (β t) (β s) (v s)) t):
    Continuous (fun t:P => (⟨(β t,v t)⟩:OriginalHorizonPhase M)):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  let p:=β t
  let e:=extChartAt STModel p
  let B:=fun s:P => (⟨(β s,v s)⟩:OriginalHorizonPhase M)
  let X:=fun s:P => ClassificationInput.phaseIn p (B s).raw
  have hs:β t∈e.source:=mem_extChartAt_source _
  have hb':ContinuousAt (e ∘ β) t:=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hs)).comp hb.continuousAt
  have hx:ContinuousAt X t:=hb'.prodMk (hu t)
  have hw:=original_horizon_phase_chart_write_continuousAt p (X t) (e.map_source hs)
  apply (hw.comp (f:=X) hx).congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)] with s hS
  have hh:ClassificationInput.phaseOut p (X s)=(B s).raw:=ClassificationInput.phaseOut_in p hS
  exact (congrArg OriginalHorizonPhase.mk hh).symm

theorem ClassificationInput.other_end_actual_every_initial_marked_state_is_continuously_read_in_every_overlapping_original_chart_not_only_at_its_own_center
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] (γ:P→ℝ→M)
    (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (hb:Continuous (fun y:P => γ y 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (y:P) (p:M) (hs:γ y 0∈(extChartAt STModel p).source):
    ContinuousAt (fun z:P => writtenOriginalMarkedFrame (γ z) L (E z) p 0) y:=by
  let b:=fun z:P => γ z 0
  let k:=fun z:P => L (b z)
  let u:=fun z:P => E z 0 0
  let v:=fun z:P => E z 1 0
  have col (w:P→SpaceTimeModel) (h:∀ x:P,ContinuousAt (fun z:P => chartForward (b x) (b z) (w z)) x):
      ContinuousAt (fun z:P => ClassificationInput.phaseIn p (b z,w z)) y:=by
    let Y:=fun z:P => (⟨(b z,w z)⟩:OriginalHorizonPhase M)
    have hY:Continuous Y:=other_end_actual_a_true_vector_over_an_arbitrary_continuous_source_is_a_continuous_native_phase_from_its_own_chart_readings b w hb h
    exact (H.original_horizon_phase_chart_read_continuousAt p (Y y) hs).comp (f:=Y) hY.continuousAt
  have hK:=col k (fun x => (hSt x).fst.snd)
  have hU:=col u (fun x => (hSt x).snd.fst)
  have hV:=col v (fun x => (hSt x).snd.snd)
  exact hK.prodMk (hU.snd.prodMk hV.snd)

end
end EMClassification
#print axioms EMClassification.other_end_actual_a_true_vector_over_an_arbitrary_continuous_source_is_a_continuous_native_phase_from_its_own_chart_readings
#print axioms EMClassification.ClassificationInput.other_end_actual_every_initial_marked_state_is_continuously_read_in_every_overlapping_original_chart_not_only_at_its_own_center
