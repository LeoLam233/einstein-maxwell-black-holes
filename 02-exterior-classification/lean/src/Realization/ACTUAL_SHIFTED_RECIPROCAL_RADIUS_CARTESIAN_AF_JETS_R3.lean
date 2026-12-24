import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_INVERSE_RADIUS_WEIGHTED_ALL_JETS_R4

/-! Off the actual finite centre, Cartesian translation preserves
all Frechet words. At the original far end the comparison of
Euclidean radii gives the uniform derivative price for that centre. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000

theorem actual_shifted_reciprocal_Euclidean_radius_weighted_all_jets (c:SpaceModel) (n:ℕ) :
    ∃C>0,∀x:SpaceModel,2*‖c‖+1<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y:SpaceModel=>‖y-c‖⁻¹) x‖≤C/‖x‖^(n+1) := by
  obtain ⟨B,B0,H⟩:=actual_reciprocal_Euclidean_radius_all_derivatives_size n
  refine ⟨B*(2:ℝ)^(n+1),mul_pos B0 (pow_pos (by norm_num) _),fun x X=>?_⟩
  let f:=fun y:SpaceModel=>‖y‖⁻¹
  have s : ‖x‖≤‖x-c‖+‖c‖ := by
    calc
      ‖x‖=‖(x-c)+c‖ := congrArg norm (sub_add_cancel x c).symm
      _≤_ := norm_add_le _ _
  have a0 : 0<‖x‖:= (show 0≤2*‖c‖+1 by positivity).trans_lt X
  have L : ‖x‖/2≤‖x-c‖ := by linarith only [s,X]
  have b0 : 0<‖x-c‖:=(half_pos a0).trans_le L
  have N : x-c≠0:=norm_pos_iff.mp b0
  have R : iteratedFDeriv ℝ n (fun y=>f (y-c)) x=iteratedFDeriv ℝ n f (x-c):=
    iteratedFDeriv_comp_sub n c x
  change ‖iteratedFDeriv ℝ n (fun y=>f (y-c)) x‖≤_
  rw [R]
  refine (H (x-c) N).trans ?_
  have p := pow_le_pow_left₀ (div_nonneg a0.le (by norm_num)) L (n+1)
  calc
    B/‖x-c‖^(n+1)≤B/(‖x‖/2)^(n+1) := div_le_div_of_nonneg_left B0.le (pow_pos (half_pos a0) _) p
    _=B*(2:ℝ)^(n+1)/‖x‖^(n+1) := by rw [div_pow,div_div_eq_mul_div]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_shifted_reciprocal_Euclidean_radius_weighted_all_jets
