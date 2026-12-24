import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
import integration_tod3.StationaryActualBoxKilling
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryTransform
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem kn_actual_the_complete_uncontracted_original_Faraday_and_Komar_two_forms_and_both_of_their_fixed_local_Hodge_duals_are_smooth_in_every_pair_of_slots_at_every_original_physical_event (H:ClassificationInput (M:=M) (S:=S)) (p:M) (sign:ℝ):
    let χ:=extChartAt STModel p
    let G:=coordTensor H.g p
    let F:=coordTensor H.F p
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) χ.target) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>writtenFixedHodge G F sign z i j) χ.target) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>coordTensor K p z i j) χ.target) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>writtenFixedHodge G (coordTensor K p) sign z i j) χ.target):=by
  intro χ G F K
  let V:=writtenGenerator H.flow p
  have O:IsOpen χ.target:=isOpen_extChartAt_target p
  have vg(z:E) (hz:z∈χ.target):ContDiffAt ℝ ∞ V z:=by
    have reg:=H.norm_original_written_flow_smooth p hz
    have base:ContDiffAt ℝ ∞ (fun y:E=>((0:ℝ),y)) z:=contDiffAt_const.prodMk contDiffAt_id
    exact ((reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z base
  have hg:=actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p
  have hf:=actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p
  have det(z:E) (hz:z∈χ.target):(G z).det<0:=actualWritten_lorentz_det_negative H.g H.lorentz p hz
  have ks(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>coordTensor K p z i j) χ.target:=by
    intro z hz
    have one(k:Ix4):ContDiffAt ℝ ∞ (fun z=>writtenKillingOne G V z k) z:=
      (((((StationaryRicci.actual_chartMetricCLM_smooth G χ.target hg) z hz).contDiffAt (O.mem_nhds hz)).clm_apply (vg z hz)).clm_apply contDiffAt_const)
    have jet(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>chartPartial (fun u=>writtenKillingOne G V u k) y l) z:=
      ((one k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have written:ContDiffAt ℝ ∞ (fun u=>writtenKillingTwo G V u i j) z:=(jet j i).sub (jet i j)
    have eq:(fun u=>coordTensor K p u i j)=ᶠ[𝓝 z] fun u=>writtenKillingTwo G V u i j:=by
      filter_upwards [O.mem_nhds hz] with u hu
      exact actualKillingTwo_is_exteriorOne H p u hu i j
    exact (written.congr_of_eventuallyEq eq).contDiffWithinAt
  exact ⟨hf,norm_actual_written_fixed_Hodge_coefficients_CTop_on χ.target G F sign hg hf det,ks,
    norm_actual_written_fixed_Hodge_coefficients_CTop_on χ.target G (coordTensor K p) sign hg ks det⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_complete_uncontracted_original_Faraday_and_Komar_two_forms_and_both_of_their_fixed_local_Hodge_duals_are_smooth_in_every_pair_of_slots_at_every_original_physical_event
