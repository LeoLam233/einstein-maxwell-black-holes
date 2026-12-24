import C30RTod5TheActualNonstationaryExtremeHeightSourceIsTheSameSmoothMatrixCurrentDerivativeOfItsOwnOriginalTimeMetricJetR2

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

def c30rTod5PhysicalOriginalTimeMatrix (G:Cov2)(z:E):M4:=
  fderiv ℝ G z (eAxis 0)

def c30rTod5PhysicalStateOfTheOldFullJet (G:Cov2)(q:J):S:=
  (G (c30rTod5FullPhysicalEventCLM q),c30rTod5FullPhysicalSlopeCLM q)

def c30rTod5PhysicalStateOfItsActualTimeJet (G:Cov2)(q:J):S×M4:=
  (c30rTod5PhysicalStateOfTheOldFullJet G q,
    c30rTod5PhysicalOriginalTimeMatrix G (c30rTod5FullPhysicalEventCLM q))

private theorem tod5_actual_coordinate_pair_operator_norm_is_at_most_the_sum_of_its_two_operators
    {A B C:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup C][NormedSpace ℝ C]
    (L:A→L[ℝ]B)(R:A→L[ℝ]C):‖L.prod R‖≤‖L‖+‖R‖:=by
  refine (L.prod R).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x=>?_ )
  change max ‖L x‖ ‖R x‖≤(‖L‖+‖R‖)*‖x‖
  exact max_le
    ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))
    ((R.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)))

/-- Both state maps are the actual old physical event and its literal
slope, with only the real metric time column added for the source.
No parameter or normal derivative of a graph is involved. -/
theorem c30rTod5_the_two_same_old_physical_full_jet_state_maps_pay_their_actual_linear_derivatives_and_uniform_operator_budgets
    (G:Cov2)(q:J)(B:ℝ)(B0:0≤B):
    let L:=c30rTod5FullPhysicalEventCLM
    let Q:=c30rTod5FullPhysicalSlopeCLM
    let z:=L q
    let Vg:=c30rTod5PhysicalOriginalTimeMatrix G
    let DZ:=((fderiv ℝ G z).comp L).prod Q
    let DY:=DZ.prod ((fderiv ℝ Vg z).comp L)
    let R:=B*‖L‖+‖Q‖
    DifferentiableAt ℝ G z→DifferentiableAt ℝ Vg z→
      ‖fderiv ℝ G z‖≤B→‖fderiv ℝ Vg z‖≤B→
    HasFDerivAt (c30rTod5PhysicalStateOfTheOldFullJet G) DZ q ∧
    HasFDerivAt (c30rTod5PhysicalStateOfItsActualTimeJet G) DY q ∧
    ‖DZ‖≤R ∧ ‖DY‖≤R+B*‖L‖:=by
  intro L Q z Vg DZ DY R gD vD ga va
  have g₀:HasFDerivAt (G ∘ (L : J→E)) ((fderiv ℝ G z).comp L) q:=gD.hasFDerivAt.comp q L.hasFDerivAt
  have v₀:HasFDerivAt (Vg ∘ (L : J→E)) ((fderiv ℝ Vg z).comp L) q:=vD.hasFDerivAt.comp q L.hasFDerivAt
  have zD:HasFDerivAt (c30rTod5PhysicalStateOfTheOldFullJet G) DZ q:=g₀.prodMk Q.hasFDerivAt
  have yD:HasFDerivAt (c30rTod5PhysicalStateOfItsActualTimeJet G) DY q:=zD.prodMk v₀
  have l₀:‖(fderiv ℝ G z).comp L‖≤B*‖L‖:=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ga (norm_nonneg _))
  have l₁:‖(fderiv ℝ Vg z).comp L‖≤B*‖L‖:=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right va (norm_nonneg _))
  have zN:‖DZ‖≤R:=(tod5_actual_coordinate_pair_operator_norm_is_at_most_the_sum_of_its_two_operators _ _).trans
    (add_le_add l₀ (le_refl ‖Q‖))
  have yN:‖DY‖≤R+B*‖L‖:=(tod5_actual_coordinate_pair_operator_norm_is_at_most_the_sum_of_its_two_operators _ _).trans
    (add_le_add zN l₁)
  exact ⟨zD,yD,zN,yN⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_same_old_physical_full_jet_state_maps_pay_their_actual_linear_derivatives_and_uniform_operator_budgets
