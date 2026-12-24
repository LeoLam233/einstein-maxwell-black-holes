import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Move an actual C² source germ, not a formal metric component, between
the chart proving the tube exists and the graph chart proving its kappa. -/
theorem other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event
    (F:E→M) (x:E) (p q:M) (hS:∀ᶠ v in 𝓝 x,F v∈(extChartAt STModel p).source)
    (hF:ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ F) x) (hq:F x∈(extChartAt STModel q).source):
    (∀ᶠ v in 𝓝 x,F v∈(extChartAt STModel q).source) ∧ ContDiffAt ℝ (1+1) ((extChartAt STModel q) ∘ F) x:=by
  let e:=extChartAt STModel p
  let a:=extChartAt STModel q
  have ht:e (F x)∈e.target:=e.map_source hS.self_of_nhds
  have hE:ContMDiffOn STModel STModel ∞ e.symm e.target:=contMDiffOn_extChartAt_symm (I:=STModel) p
  have hAt:ContMDiffAt STModel STModel ∞ e.symm (e (F x)):=(hE _ ht).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ht)
  have hw:ContMDiffAt 𝓘(ℝ,E) STModel (1+1) (e ∘ F) x:=hF.contMDiffAt
  have hinv:ContMDiffAt STModel STModel (1+1) e.symm (e (F x)):=hAt.of_le (by simp)
  have hTrue:ContMDiffAt 𝓘(ℝ,E) STModel (1+1) F x:=(hinv.comp x hw).congr_of_eventuallyEq
    (hS.mono (fun v hv => (e.left_inv hv).symm))
  have ha:ContMDiffAt STModel STModel ∞ a (F x):=contMDiffAt_extChartAt' (I:=STModel) (x:=q)
    (by simpa only [a,extChartAt_source] using hq)
  have ha':ContMDiffAt STModel STModel (1+1) a (F x):=ha.of_le (by simp)
  exact ⟨hTrue.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source q).mem_nhds hq),(ha'.comp x hTrue).contDiffAt⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event
