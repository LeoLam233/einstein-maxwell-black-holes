import TOD2_NORM_BOUNDED_DENOMINATOR_TWO_JETS_R3

/-! Preserve the leading one as well as the two true derivatives
when taking a positive bounded-away-from-zero reciprocal. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_relative_two_jet_inverse_one
    (f:SpaceModel→ℝ) (x:SpaceModel) (A w₀ w₁ w₂:ℝ)
    (A0:0≤A) (w₀0:0≤w₀) (w₁0:0≤w₁) (w₂0:0≤w₂) (W:w₁^2≤w₂)
    (B:(1/2:ℝ)≤f x)
    (F:NormWeightedCartesianJet f 1 x (A*w₀) (A*w₁) (A*w₂)) :
    let C:=2*A+(2+4*A+(16*A^2+4*A))
    NormWeightedCartesianJet (fun y=>(f y)⁻¹) 1 x (C*w₀) (C*w₁) (C*w₂) := by
  intro C
  have f0 : 0<f x := lt_of_lt_of_le (by norm_num) B
  have fI : (f x)⁻¹≤2 := by
    rw [inv_le_comm₀ f0 (by norm_num : (0:ℝ)<2)]
    norm_num at B ⊢
    exact B
  have K : |(f x)⁻¹-1|≤2*A*w₀ := by
    rw [show (f x)⁻¹-1= (1-f x)*(f x)⁻¹ by field_simp [f0.ne']]
    rw [abs_mul,abs_sub_comm (1:ℝ),abs_of_pos (inv_pos.mpr f0)]
    exact (mul_le_mul F.value fI (inv_nonneg.mpr f0.le) (mul_nonneg A0 w₀0)).trans_eq (by ring)
  have P : 2*A≤C := le_add_of_nonneg_right (by positivity)
  have Q : 2+4*A+(16*A^2+4*A)≤C := le_add_of_nonneg_left (by positivity)
  let J := fun i j:Ix3=>norm_original_inverse_ordinary_scalar_price f x (endUnitAxis i)
    (endUnitAxis j) F.reg A w₁ w₂ A0 w₁0 w₂0 W B (F.first i) (F.first j) (F.second i j)
  exact ⟨F.reg.inv f0.ne',K.trans (mul_le_mul_of_nonneg_right P w₀0),
    fun i=>(J i i).du.trans (mul_le_mul_of_nonneg_right Q w₁0),
    fun i j=>(J i j).second.trans (mul_le_mul_of_nonneg_right Q w₂0)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_relative_two_jet_inverse_one
