import TOD6_OTHER_END_ACTUAL_CORNER_COALESCENCE_RATES_R2
open Set Filter Function
namespace EMClassification
noncomputable section

/-- Although the angle may collapse at infinity, the original two inward
directions -v and w have a common positive local test e=w-v. Its exact
price on both sheets is the same half squared physical gap. -/
theorem other_end_actual_corner_difference_has_the_same_half_gap_on_both_inward_normals
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hS : ∀ a b, h a b=h b a)
    (v w : V) (hv : h v v=1) (hw : h w w=1) :
    h (-v) (w-v) = h (v-w) (v-w)/2 ∧ h w (w-v) = h (v-w) (v-w)/2 := by
  simp only [map_neg,LinearMap.neg_apply,map_sub,LinearMap.sub_apply,hv,hw,hS w v]
  constructor <;> ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_difference_has_the_same_half_gap_on_both_inward_normals
