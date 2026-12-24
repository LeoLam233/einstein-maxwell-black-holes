import TOD6_HORIZON_ACTUAL_CORNER_AXIS_FOR_OPPOSITE_LIMITS

open Set Filter Function Metric
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- Split the physical base point in the chosen unit-axis direction
and its genuine transverse plane; the representative is unique
without assuming an auxiliary coordinate system. -/
theorem horizon_corner_actual_transverse_axis_split
    (e x : SpaceModel) (he : ‖e‖ = 1) :
    let z := inner ℝ e x
    let y := x-z • e
    x = z • e+y ∧ inner ℝ e y = 0 ∧
      ∀ (s : ℝ) (y' : SpaceModel), s • e+y' = x → inner ℝ e y' = 0 →
        s = z ∧ y' = y := by
  dsimp only
  have hE : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  refine ⟨by abel,by rw [inner_sub_right,real_inner_smul_right,hE,mul_one,sub_self],?_⟩
  intro s y' hs ht
  have hz : s = inner ℝ e x := by
    rw [←hs,inner_add_right,real_inner_smul_right,hE,ht,mul_one,add_zero]
  refine ⟨hz,?_⟩
  rw [←hz,←hs]
  abel

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_transverse_axis_split
