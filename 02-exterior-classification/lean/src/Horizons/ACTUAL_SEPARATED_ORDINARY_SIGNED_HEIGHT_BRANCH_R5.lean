import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TOD6_HORIZON_ACTUAL_SEPARATED_SINGLE_CONVEX_ACTUAL_CHART_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_PHYSICAL_FLATTEN_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_ordinary_actual_signed_halfspace_fixed_convex (c : ℝ) :
    Convex ℝ {x : Y × ℝ | 0 < c*x.2} := by
  intro x hx y hy a b ha hb hab
  change 0 < c*x.2 at hx
  change 0 < c*y.2 at hy
  change 0 < c*(a*x.2+b*y.2)
  have h : 0 < a ∨ 0 < b := by
    by_contra! hn
    linarith [hn.1,hn.2]
  rw [mul_add,show c*(a*x.2)=a*(c*x.2) by ring,show c*(b*y.2)=b*(c*y.2) by ring]
  rcases h with ha'|hb'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)

theorem original_ordinary_actual_signed_height_has_one_branch
    (E : Set X) (p : X) (a : OpenPartialHomeomorph X (Y × ℝ))
    (hp : p ∈ a.source) (b : Y → ℝ) (hb : Continuous b) (c : ℝ)
    (hRead : ∀ x ∈ a.source, x ∈ E ↔ 0 < c*((a x).2-b (a x).1)) :
    Nonempty (OriginalLocalExteriorBranchPair E p) := by
  let A : OpenPartialHomeomorph X (Y × ℝ) := a.transHomeomorph (originalOrdinaryActualHeightFlatten b hb)
  have hS : A.source = a.source := rfl
  refine original_local_branch_pair_of_one_convex_actual_chart E p A (hS.symm ▸ hp)
    {x : Y × ℝ | 0 < c*x.2} (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    (original_ordinary_actual_signed_halfspace_fixed_convex c) ?_
  intro x hx
  change x ∈ E ↔ 0 < c*((a x).2-b (a x).1)
  exact hRead x (hS ▸ hx)

end
end EMClassification
#print axioms EMClassification.original_ordinary_actual_signed_halfspace_fixed_convex
#print axioms EMClassification.original_ordinary_actual_signed_height_has_one_branch