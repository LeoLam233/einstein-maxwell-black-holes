import TOD6_HORIZON_ACTUAL_LOCAL_OBSERVER_PHASE_METRIC_READ
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_COMPACT_IMAGE_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- True original chart phase over a compact chart buffer. The
observer is allowed to have been constructed only on the original
compact set under consideration. -/
theorem ClassificationInput.original_auxiliary_null_phase_compact_on_actual_written_buffer
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (p : M) (C : Set SpaceTimeModel) (hC : IsCompact C)
    (hRoom : C ⊆ (extChartAt STModel p).target)
    (hV : ∀ z ∈ C, ContDiffAt ℝ ∞ (writtenTime V p) z)
    (ht : ∀ z ∈ C, H.g ((extChartAt STModel p).symm z)
      (V ((extChartAt STModel p).symm z)) (V ((extChartAt STModel p).symm z)) < 0) :
    let W : Set GeodesicState := {q | q.1 ∈ C ∧
      H.originalAuxiliaryNullMetric V p q.1 q.2 q.2 = 1 ∧
      chartB (coordTensor H.g p) q.1 q.2 q.2 = 0 ∧
      chartB (coordTensor H.g p) q.1 q.2 (writtenTime H.timeDirection p q.1) ≤ 0}
    IsCompact ((fun q => (⟨phaseOut p q⟩ : OriginalHorizonPhase M)) '' W) := by
  dsimp only
  let O := extChartAt STModel p
  have hS : ChartCone (coordTensor H.g p) C (writtenTime V p) :=
    actual_chart_cone_with_local_observer H.g H.g_smooth H.lorentz V p hRoom
      (fun z hz => (hV z hz).continuousAt.continuousWithinAt) ht
  have hb := actualChartB_smooth H.g H.g_smooth p
  have hA : ContinuousOn (H.originalAuxiliaryNullMetric V p) C := by
    intro z hz
    have hTarget : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
    exact (horizon_auxiliary_observer_form_smooth_at (chartB (coordTensor H.g p))
      (writtenTime V p) z (hb.contDiffAt (hTarget.mem_nhds (hRoom hz))) (hV z hz)
      (hS.time z hz).ne).continuousAt.continuousWithinAt
  have hCau : ChartCone (coordTensor H.g p) C (writtenTime H.timeDirection p) :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p hRoom
  have hComp := (horizon_original_auxiliary_null_phase_compact_on_buffer
    hCau C hC Subset.rfl (hb.continuousOn.mono hRoom) ((H.direction_continuous p).mono hRoom)
    (H.originalAuxiliaryNullMetric V p) hA
      (fun z hz u hu => horizon_auxiliary_observer_form_pos hS hz u hu)).1
  exact original_horizon_phase_compact_chart_image p _ hComp (fun _ hq => hRoom hq.1)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_auxiliary_null_phase_compact_on_actual_written_buffer
