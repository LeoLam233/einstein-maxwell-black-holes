import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_TOPOLOGY_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original phase transition is continuous on its actual overlap.
In particular, the phase chart reads open sets on the original room. -/
theorem ClassificationInput.original_horizon_phase_chart_read_open
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (V : Set GeodesicState)
    (hV : IsOpen V) :
    IsOpen {z : OriginalHorizonPhase M | z.raw.1 ∈ (extChartAt STModel p).source ∧
      phaseIn p z.raw ∈ V} := by
  intro j
  let D := {w : GeodesicState // w.1 ∈ (extChartAt STModel j).target}
  let R : D → OriginalHorizonPhase M := originalHorizonPhaseChartWrite j
  let f := H.rechart j p
  let U : Set D := {w | (R w).raw.1 ∈ (extChartAt STModel p).source}
  have hU : IsOpen U := (isOpen_extChartAt_source p).preimage
    (original_horizon_phase_base_continuous.comp (original_horizon_phase_chart_write_continuous j))
  have hWritten (w : D) (hw : w ∈ U) :
      phaseIn p (R w).raw = stateMap f w.val := by
    have hj : (R w).raw.1 ∈ (extChartAt STModel j).source :=
      (extChartAt STModel j).map_target w.property
    have he : phaseIn j (R w).raw = w.val := phaseIn_out j w.property
    rw [← he]
    exact Prod.ext (H.rechart_val hj p).symm (H.rechart_deriv hj hw (R w).raw.2).symm
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  change w ∈ U ∧ phaseIn p (R w).raw ∈ V at hw
  have hj : (R w).raw.1 ∈ (extChartAt STModel j).source :=
    (extChartAt STModel j).map_target w.property
  have he : phaseIn j (R w).raw = w.val := phaseIn_out j w.property
  have hf : ContDiffAt ℝ (1+1) f w.val.1 := by
    rw [← congrArg Prod.fst he]
    exact (H.rechart_iso hj hw.1).smooth
  have hC : ContinuousAt (stateMap f) w.val :=
    (hf.continuousAt.comp continuous_fst.continuousAt).prodMk
      ((hf.fderiv_right_succ.continuousAt.comp continuous_fst.continuousAt).clm_apply
        continuous_snd.continuousAt)
  have hAt : ContinuousAt (fun u : D => stateMap f u.val) w :=
    hC.comp continuous_subtype_val.continuousAt
  have hv : stateMap f w.val ∈ V := hWritten w hw.1 ▸ hw.2
  filter_upwards [hU.mem_nhds hw.1,hAt.eventually (hV.mem_nhds hv)] with w' hw' hv'
  exact ⟨hw',by rwa [hWritten w' hw']⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_phase_chart_read_open
