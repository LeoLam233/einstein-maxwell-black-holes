import C30RTod5TheTwoActualPhysicalStateMapsOfTheOldFullJetHaveTheirExactCoordinateDerivativeAndMeasuredOperatorNormsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "S" => Tod5PhysicalMatrixAndGraphSlope
local notation "J" => ActualGraphFullJet

theorem c30rTod5_the_real_positive_old_flux_has_its_original_operator_price_from_the_same_differentiated_physical_state
    (G:Cov2)(q:J)(i:Ix4)(A B:ℝ)(A0:0≤A)(B0:0≤B):
    let L:=c30rTod5FullPhysicalEventCLM
    let Q:=c30rTod5FullPhysicalSlopeCLM
    let z:=L q
    let F:=c30rTod5OwnMatrixConormalCurrent i
    let Z:=c30rTod5PhysicalStateOfTheOldFullJet G
    let Vg:=c30rTod5PhysicalOriginalTimeMatrix G
    DifferentiableAt ℝ G z→DifferentiableAt ℝ Vg z→
    ‖fderiv ℝ G z‖≤B→‖fderiv ℝ Vg z‖≤B→
    Z q∈c30rTod5PhysicalSlopeCurrentRoom→‖fderiv ℝ F (Z q)‖≤A→
    DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) q ∧
    ‖fderiv ℝ (actualGraphVerticalFrozenJetFlux G i) q‖≤A*(B*‖L‖+‖Q‖):=by
  intro L Q z F Z Vg gD vD gb vb p pr
  let J₀:=((fderiv ℝ G z).comp L).prod Q
  obtain ⟨dZ,_,zN,_⟩:=
    c30rTod5_the_two_same_old_physical_full_jet_state_maps_pay_their_actual_linear_derivatives_and_uniform_operator_budgets
      G q B B0 gD vD gb vb
  obtain ⟨o,fS⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have df:DifferentiableAt ℝ F (Z q):=((fS i).contDiffAt (o.mem_nhds p)).differentiableAt (by simp)
  have a:HasFDerivAt (F ∘ Z) ((fderiv ℝ F (Z q)).comp J₀) q:=df.hasFDerivAt.comp q dZ
  have eq:actualGraphVerticalFrozenJetFlux G i=F ∘ Z:=funext (fun _=>rfl)
  rw [eq]
  refine ⟨a.differentiableAt,?_⟩
  rw [a.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul pr zN (norm_nonneg _) A0)

theorem c30rTod5_the_genuine_old_time_source_has_its_exact_local_physical_operator_price_from_the_same_differentiated_matrix_time_jet
    (G:Cov2)(q:J)(A B:ℝ)(A0:0≤A)(B0:0≤B):
    let L:=c30rTod5FullPhysicalEventCLM
    let Q:=c30rTod5FullPhysicalSlopeCLM
    let z:=L q
    let Z:=c30rTod5PhysicalStateOfTheOldFullJet G
    let Y:=c30rTod5PhysicalStateOfItsActualTimeJet G
    let Vg:=c30rTod5PhysicalOriginalTimeMatrix G
    DifferentiableAt ℝ G z→DifferentiableAt ℝ Vg z→
    ‖fderiv ℝ G z‖≤B→‖fderiv ℝ Vg z‖≤B→
    Z q∈c30rTod5PhysicalSlopeCurrentRoom→
    (∀ᶠ y in 𝓝 q,DifferentiableAt ℝ G (L y) ∧ Z y∈c30rTod5PhysicalSlopeCurrentRoom)→
    ‖fderiv ℝ c30rTod5MatrixCurrentTrueHeightSource (Y q)‖≤A→
    DifferentiableAt ℝ (actualGraphVerticalOriginalLowerSource G) q ∧
    ‖fderiv ℝ (actualGraphVerticalOriginalLowerSource G) q‖≤A*((B*‖L‖+‖Q‖)+B*‖L‖):=by
  intro L Q z Z Y Vg gD vD gb vb p near pr
  let J₀:=((fderiv ℝ G z).comp L).prod Q
  let J₁:=J₀.prod ((fderiv ℝ Vg z).comp L)
  obtain ⟨_,dY,_,yN⟩:=
    c30rTod5_the_two_same_old_physical_full_jet_state_maps_pay_their_actual_linear_derivatives_and_uniform_operator_budgets
      G q B B0 gD vD gb vb
  obtain ⟨o,_⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have atp:Y q∈c30rTod5PhysicalSlopeCurrentRoom×ˢ(univ:Set M4):=⟨p,mem_univ _⟩
  let H:=c30rTod5MatrixCurrentTrueHeightSource
  have hS:=c30rTod5_the_universal_original_height_source_is_smooth_on_the_same_actual_matrix_conormal_room_with_any_physical_time_metric_jet
  have dH:DifferentiableAt ℝ H (Y q):=(hS.contDiffAt ((o.prod isOpen_univ).mem_nhds atp)).differentiableAt (by simp)
  have a:HasFDerivAt (H ∘ Y) ((fderiv ℝ H (Y q)).comp J₁) q:=dH.hasFDerivAt.comp q dY
  have eq:actualGraphVerticalOriginalLowerSource G=ᶠ[𝓝 q]H ∘ Y:=
    near.mono (fun y hy=>
      (c30rTod5_the_actual_tilted_graph_flux_and_true_height_source_are_those_of_its_very_same_physical_metric_and_written_time_jet
        G y hy.1 hy.2).2)
  have hd:=a.congr_of_eventuallyEq eq
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul pr yN (norm_nonneg _) A0)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_positive_old_flux_has_its_original_operator_price_from_the_same_differentiated_physical_state
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_old_time_source_has_its_exact_local_physical_operator_price_from_the_same_differentiated_matrix_time_jet
