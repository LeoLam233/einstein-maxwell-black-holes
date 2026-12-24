import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_CHART_READ_OPEN

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem original_horizon_phase_chart_write_continuousAt
    (p : M) (q : GeodesicState) (hq : q.1 ∈ (extChartAt STModel p).target) :
    ContinuousAt (fun w => (⟨ClassificationInput.phaseOut p w⟩ : OriginalHorizonPhase M)) q := by
  let A : Set GeodesicState := Prod.fst ⁻¹' (extChartAt STModel p).target
  have hOpen : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
  have hAn : A ∈ 𝓝 q := (hOpen.preimage continuous_fst).mem_nhds hq
  have hC : ContinuousOn (fun w => (⟨ClassificationInput.phaseOut p w⟩ : OriginalHorizonPhase M)) A :=
    continuousOn_iff_continuous_domRestrict.mpr (original_horizon_phase_chart_write_continuous p)
  exact hC.continuousAt hAn

theorem ClassificationInput.original_horizon_phase_chart_read_continuousAt
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (q : OriginalHorizonPhase M) (hq : q.raw.1 ∈ (extChartAt STModel p).source) :
    ContinuousAt (fun w : OriginalHorizonPhase M => phaseIn p w.raw) q := by
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨V,hVU,hV,hqV⟩ := mem_nhds_iff.mp hU
  refine mem_of_superset ((H.original_horizon_phase_chart_read_open p V hV).mem_nhds
    ⟨hq,hqV⟩) (fun _ hw => hVU hw.2)

end
end EMClassification
#print axioms EMClassification.original_horizon_phase_chart_write_continuousAt
#print axioms EMClassification.ClassificationInput.original_horizon_phase_chart_read_continuousAt
