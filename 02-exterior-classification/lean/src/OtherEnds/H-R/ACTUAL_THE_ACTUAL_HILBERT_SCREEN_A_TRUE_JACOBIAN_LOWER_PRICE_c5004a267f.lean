import TOD6_OTHER_END_ACTUAL_THE_TRUE_TIME_FIRST_EUCLIDEAN_SCREEN_TERMINAL_COORDINATES_AND_THE_ORIGINAL_HEIGHT_FIRST_PRODUCT_TUBE_ARE_IDENTIFIED_WITH_BOTH_NORM_PRICES_AND_THE_EXACT_TWO_COMPONENT_ENERGY_R2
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

theorem original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm (v:HorizonPhysicalScreen):
    ‖((v 0,v 1):ℝ×ℝ)‖≤‖v‖:=by
  have he:= (true_original_signed_terminal_and_physical_tube_labels_agree_with_both_direction_prices_and_exact_euclidean_energy 0 v).2.2.2.2.2.2
  have h0:|v 0|≤‖v‖:=by nlinarith [sq_abs (v 0),sq_nonneg (v 1),abs_nonneg (v 0),norm_nonneg v]
  have h1:|v 1|≤‖v‖:=by nlinarith [sq_abs (v 1),sq_nonneg (v 0),abs_nonneg (v 1),norm_nonneg v]
  simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le h0 h1

theorem actual_inverse_norm_of_the_terminal_parameter_rebase_transfers_an_original_lower_jacobian_price_to_every_terminal_direction_without_preserving_the_two_screen_norms
    {X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A:X≃L[ℝ]Y) (J:Y→L[ℝ]Z) (c:ℝ) (hc:0<c) (hJ:∀ v:Y,c*‖v‖≤‖J v‖):
    let K:=‖A.symm.toContinuousLinearMap‖+1
    0<c/K ∧ ∀ v:X,(c/K)*‖v‖≤‖J (A v)‖:=by
  let K:=‖A.symm.toContinuousLinearMap‖+1
  have hK:0<K:=by positivity
  refine ⟨div_pos hc hK,?_⟩
  intro v
  have h:‖v‖≤‖A.symm.toContinuousLinearMap‖*‖A v‖:=by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using A.symm.toContinuousLinearMap.le_opNorm (A v)
  have h':‖v‖≤K*‖A v‖:=h.trans (mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (norm_nonneg _))
  calc
    (c/K)*‖v‖≤(c/K)*(K*‖A v‖):=mul_le_mul_of_nonneg_left h' (div_pos hc hK).le
    _=c*‖A v‖:=by rw [←mul_assoc,div_mul_cancel₀ c hK.ne']
    _≤‖J (A v)‖:=hJ _
end
end EMClassification
#print axioms EMClassification.actual_inverse_norm_of_the_terminal_parameter_rebase_transfers_an_original_lower_jacobian_price_to_every_terminal_direction_without_preserving_the_two_screen_norms
