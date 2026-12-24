import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_MINIMAL_TRICHOTOMY_R4
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The moving-base chart is used on both sides. Continuity in the
marked tangent-bundle topology follows from the native flow equation. -/
theorem ClassificationInput.other_end_actual_normalized_null_orbit_is_continuous_in_its_genuine_tangent_phase
    (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p)
    (z:ℝ→OriginalHorizonPhase M) (h:∀ t,H.OriginalNormalizedNullAt O (fun s => (z s).raw) t) :
    Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let p:=(z t).raw.1
  let e:=extChartAt STModel p
  let v:=fun s:ℝ => phaseIn p (z s).raw
  have hs : (z t).raw.1∈e.source := mem_extChartAt_source p
  have hv : ContinuousAt v t := ((h t).2 p hs).continuousAt
  have ht : (v t).1∈e.target := e.map_source hs
  have hw:=original_horizon_phase_chart_write_continuousAt p (v t) ht
  apply (hw.comp (f:=v) hv).congr_of_eventuallyEq
  filter_upwards [(h t).1.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)] with s hS
  have heq : phaseOut p (v s)=(z s).raw := phaseOut_in p hS
  exact (congrArg OriginalHorizonPhase.mk heq).symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_normalized_null_orbit_is_continuous_in_its_genuine_tangent_phase
