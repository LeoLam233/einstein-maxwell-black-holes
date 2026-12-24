import TOD6_HORIZON_GENERATOR_ACTUAL_OUTSIDE_DEFINING_AFFINE_GERM_R6
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Old-cut limit labels lying on the true frontier automatically
give zero graph height in a neighboring fixed affine chart: no marked
center equation is needed as a separate family hypothesis. -/
theorem ClassificationInput.other_end_actual_true_DOC_frontier_reads_as_zero_on_every_original_ordinary_graph_near_its_center
    (H : ClassificationInput (M:=M) (S:=S)) {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) :
    let e := extChartAt STModel p
    ∀ᶠ q in 𝓝 p, q∈frontier H.outside →
      horizonActualGraphDefining D.b (D.L.symm (e q-e p)) = 0 := by
  let e := extChartAt STModel p
  let Y := fun q => D.L.symm (e q-e p)
  let f := fun q => horizonActualGraphDefining D.b (Y q)
  have hsrc : p∈e.source := mem_extChartAt_source p
  have hY (q:M) (hq:q∈e.source) : ContinuousAt Y q :=
    D.L.symm.continuous.continuousAt.comp
      (((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hq)).sub continuousAt_const)
  have hY0 : Y p=0 := by simp only [Y,sub_self,map_zero]
  have hT : Tendsto Y (𝓝 p) (𝓝 0) := hY0 ▸ (hY p hsrc).tendsto
  have hcB : Continuous (fun y : SpaceTimeModel => D.b (nullAreaGraphProjection y)) := D.lip.continuous.comp nullAreaGraphProjection.continuous
  have hT0 : Continuous (fun y : SpaceTimeModel => y 0) := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 4 => ℝ) 0).continuous
  have hc : Continuous (horizonActualGraphDefining D.b) := hT0.sub hcB
  have hSign : ∀ᶠ q in 𝓝 p, q∈H.outside ↔ f q<0 := by
    filter_upwards [hT.eventually D.original_horizon_outside_defining_affine_germ,
      (isOpen_extChartAt_source p).mem_nhds hsrc] with q hq hs
    have he : e p+D.L (Y q)=e q := by change e p+D.L (D.L.symm (e q-e p))=e q; rw [D.L.apply_symm_apply]; abel
    change e.symm (e p+D.L (Y q))∈H.outside ↔ f q<0 at hq
    rwa [he,e.left_inv hs] at hq
  obtain ⟨U,hU,hOp,hu⟩ := mem_nhds_iff.mp hSign
  filter_upwards [hOp.mem_nhds hu,(isOpen_extChartAt_source p).mem_nhds hsrc] with q hq hs
  intro hF
  change f q=0
  have hd : ContinuousAt f q := hc.continuousAt.comp (hY q hs)
  have hOut : q∉H.outside := by
    intro hIn
    exact hF.2 (mem_interior_iff_mem_nhds.mpr (H.actualOutside_isOpen.mem_nhds hIn))
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff_nhds.mp hF.1 (U∩f ⁻¹' Ioi 0)
      (inter_mem (hOp.mem_nhds hq) (hd.preimage_mem_nhds (Ioi_mem_nhds h)))
    exact (not_lt_of_ge hy.2.le) ((hU hy.1).mp hyD)
  · exact le_of_not_gt (fun hn => hOut ((hU hq).mpr hn))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_DOC_frontier_reads_as_zero_on_every_original_ordinary_graph_near_its_center
