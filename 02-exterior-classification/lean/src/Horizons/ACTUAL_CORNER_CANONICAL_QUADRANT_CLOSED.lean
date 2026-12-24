import TOD6_HORIZON_ACTUAL_CORNER_EXACT_QUADRANT_CLOSURE_R2
open Set
namespace EMClassification
variable {Y : Type*} [TopologicalSpace Y]
theorem original_corner_exact_closed_quadrant_isClosed :
    IsClosed (originalCornerClosedQuadrant : Set (Y × (ℝ × ℝ))) :=
  (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
end EMClassification
#print axioms EMClassification.original_corner_exact_closed_quadrant_isClosed