import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SINGLE_BRANCH
import TOD6_HORIZON_ACTUAL_SEPARATED_SAME_QUADRANT_PATCH_CONNECTED
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

/-- Flatten a single actual ordinary frontier by subtracting its
original height. The inverse adds exactly the same height. -/
def originalOrdinaryActualHeightFlatten (b : Y → ℝ) (hb : Continuous b) :
    (Y × ℝ) ≃ₜ (Y × ℝ) where
  toFun w := (w.1,w.2-b w.1)
  invFun w := (w.1,w.2+b w.1)
  left_inv w := Prod.ext rfl (sub_add_cancel w.2 (b w.1))
  right_inv w := Prod.ext rfl (add_sub_cancel_right w.2 (b w.1))
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hb.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hb.comp continuous_fst))

theorem original_ordinary_actual_height_flatten_positive_side
    (b : Y → ℝ) (hb : Continuous b) (w : Y × ℝ) :
    0 < (originalOrdinaryActualHeightFlatten b hb w).2 ↔ b w.1 < w.2 :=
  sub_pos

theorem original_ordinary_actual_height_flatten_negative_side
    (b : Y → ℝ) (hb : Continuous b) (w : Y × ℝ) :
    (originalOrdinaryActualHeightFlatten b hb w).2 < 0 ↔ w.2 < b w.1 :=
  sub_lt_zero

end
end EMClassification
#print axioms EMClassification.originalOrdinaryActualHeightFlatten
#print axioms EMClassification.original_ordinary_actual_height_flatten_positive_side
#print axioms EMClassification.original_ordinary_actual_height_flatten_negative_side
