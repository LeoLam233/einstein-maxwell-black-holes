import TOD2_NORM_ORIGINAL_FAR_CHART_GERM
import TOD2_ANY_END_KID_03_R3

import TOD2_NORM_ACTUAL_CUT_SHAPE_R2
import TOD2_NORM_AF_INVERSE_R2

/-! Enlarge the original AF radius once. Every sufficiently far
point then has an actual cut-chart neighbourhood with uniformly
nonsingular original h, without any smooth global chart hypothesis. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3750
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_tail_same_far_coercive
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→
      (∀i j,|H.endMetric x i j-(if i=j then 1 else 0)|≤1/6) ∧
      IsUnit (H.endMetric x).det ∧ (∀i j,|((H.endMetric x)⁻¹) i j|≤2) := by
  have AF : AFFalloff H.selectedEnd.R₀ H.selectedEnd.exponent H.endMetric H.endSecond :=
    H.selectedEnd.af
  obtain ⟨R,hR,F⟩ := original_af_uniform_far_spacelike_matrix AF
  refine ⟨max (max H.R 1) R,le_max_left _ _,fun x hx=>?_⟩
  obtain ⟨P,Q⟩ := F x ((le_max_right _ _).trans_lt hx)
  exact ⟨P,norm_original_cut_metric_det_unit_of_coercive _ Q,norm_original_cut_metric_inverse_uniform _ P⟩

def anyEnd_normEndTailGerm (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (R : ℝ) : Set E :=
  {y|R<‖y‖ ∧ H.selectedEnd.ι y∈(extChartAt STModel p).source}

theorem OriginalKIDEndContext.norm_original_tailGerm_open
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (R : ℝ)
    (hR : H.selectedEnd.R₀≤R) :
    IsOpen (anyEnd_normEndTailGerm H p R) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx₀ : H.selectedEnd.R₀<‖x‖ := hR.trans_lt hx.1
  have ho : IsOpen {y:E|H.selectedEnd.R₀<‖y‖} := isOpen_lt continuous_const continuous_norm
  have hO : IsOpen {y:E|R<‖y‖} := isOpen_lt continuous_const continuous_norm
  have c := (H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds hx₀)).continuousAt
  have C : ∀ᶠ y in 𝓝 x,H.selectedEnd.ι y∈(extChartAt STModel p).source :=
    c.eventually ((isOpen_extChartAt_source p).eventually_mem hx.2)
  filter_upwards [hO.eventually_mem hx.1,C] with y hy hz
  exact ⟨hy,hz⟩

theorem OriginalKIDEndContext.norm_original_far_selected_chart_supply
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let O := anyEnd_normEndTailGerm H p R
      IsOpen O ∧ x∈O ∧ (∀y∈O,H.R<‖y‖) ∧
      (∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source) ∧
      (∀y∈O,IsUnit (H.endMetric y).det) ∧
      (∀i j,|H.endMetric x i j-(if i=j then 1 else 0)|≤1/6) := by
  obtain ⟨R,hR,B⟩ := H.norm_original_tail_same_far_coercive
  refine ⟨R,hR,fun x hx=>?_⟩
  have hp : H.R≤R := (le_max_left _ _).trans hR
  let p := H.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm H p R
  refine ⟨H.norm_original_tailGerm_open p R (H.beyond_original_radius.le.trans hp),
    ⟨hx,mem_extChartAt_source p⟩,fun y hy=>hp.trans_lt hy.1,fun y hy=>hy.2,
    fun y hy=>(B y hy.1).2.1,(B x hx).1⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_tail_same_far_coercive
#print axioms EMClassification.OriginalKIDEndContext.norm_original_tailGerm_open
#print axioms EMClassification.OriginalKIDEndContext.norm_original_far_selected_chart_supply

