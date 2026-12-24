import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_any_genuine_C2_output_chart_transfers_to_the_same_true_central_spacetime_chart_with_intrinsic_derivative
    (_H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E→M) (x:E) (j:M) (hS:∀ᶠ y in 𝓝 x,F y∈(extChartAt STModel j).source)
    (hD:ContDiffAt ℝ (1+1) ((extChartAt STModel j) ∘ F) x):
    let p:=F x
    let d:=extChartAt STModel p
    ContDiffAt ℝ (1+1) (d ∘ F) x ∧ ∀ v:E,fderiv ℝ (d ∘ F) x v=mfderiv 𝓘(ℝ,E) STModel F x v:=by
  let e:=extChartAt STModel j
  let p:=F x
  let d:=extChartAt STModel p
  have hp:p∈e.source:=hS.self_of_nhds
  have hESmooth:ContMDiffAt STModel STModel ∞ e.symm (e p):=(contMDiffOn_extChartAt_symm (n:=∞) j).contMDiffAt
    ((isOpen_extChartAt_target j).mem_nhds (e.map_source hp))
  have hE:ContMDiffAt STModel STModel (1+1) e.symm (e p):=hESmooth.of_le (by norm_num)
  have hW:ContMDiffAt 𝓘(ℝ,E) STModel (1+1) (e ∘ F) x:=contMDiffAt_iff_contDiffAt.mpr hD
  have hF:ContMDiffAt 𝓘(ℝ,E) STModel (1+1) F x:=(hE.comp x hW).congr_of_eventuallyEq
    (hS.mono (fun y hy=>(e.left_inv hy).symm))
  have hCSmooth:ContMDiffAt STModel STModel ∞ d p:=
    (contMDiffOn_extChartAt (I:=STModel) (x:=p) (n:=∞)).contMDiffAt (by simpa only [extChartAt_source] using (isOpen_extChartAt_source (I:=STModel) p).mem_nhds (mem_extChartAt_source (I:=STModel) p))
  have hC:ContMDiffAt STModel STModel (1+1) d p:=hCSmooth.of_le (by norm_num)
  have hh:ContDiffAt ℝ (1+1) (d ∘ F) x:=contMDiffAt_iff_contDiffAt.mp (hC.comp x hF)
  refine ⟨hh,?_⟩
  intro v
  have hid:(mfderiv STModel STModel d p:SpaceTimeModel→L[ℝ]SpaceTimeModel)=ContinuousLinearMap.id ℝ SpaceTimeModel:=
    mfderiv_extChartAt_self (I:=STModel) (x:=p)
  have h:=mfderiv_comp_apply x (g:=d) (f:=F) (hC.mdifferentiableAt (by norm_num)) (hF.mdifferentiableAt (by norm_num)) v
  rw [mfderiv_eq_fderiv] at h
  exact h.trans (congrArg (fun l:SpaceTimeModel→L[ℝ]SpaceTimeModel=>l (mfderiv 𝓘(ℝ,E) STModel F x v)) hid)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_genuine_C2_output_chart_transfers_to_the_same_true_central_spacetime_chart_with_intrinsic_derivative
