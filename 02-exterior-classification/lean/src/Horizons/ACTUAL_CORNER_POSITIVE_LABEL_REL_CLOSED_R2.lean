import TOD2_WEDGE_TRUE_VERTICAL_SIDE_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

/-- A genuine gap-positive point in the closure of the upward
gradient label remains on that label. The separation is needed only
inside the original gap-positive set, not across its boundary. -/
theorem horizon_corner_positive_label_relatively_closed
    {X : Type*} [TopologicalSpace X] {W : Set X} {F : X → ℝ}
    (hW : IsOpen W) (hF : ContinuousOn F W)
    (κ : ℝ) (hκ : 0 < κ)
    (hGap : ∀ x ∈ W, F x ≤ -κ ∨ κ ≤ F x) :
    closure {x | x ∈ W ∧ 0 < F x} ∩ W ⊆ {x | x ∈ W ∧ 0 < F x} := by
  intro x hx
  refine ⟨hx.2,?_⟩
  by_contra! hn
  have hf : F x < 0 := by
    rcases hGap x hx.2 with h|h
    · exact h.trans_lt (neg_lt_zero.mpr hκ)
    · exact False.elim ((not_le_of_gt hκ) (h.trans hn))
  have hN : ∀ᶠ y in 𝓝 x, y ∈ W ∧ F y < 0 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx.2).and ((hF.continuousAt (hW.mem_nhds hx.2)).eventually (Iio_mem_nhds hf))
  exact (mem_closure_iff_nhds.mp hx.1) _ hN |>.elim fun y hy =>
    (not_lt_of_ge hy.1.2.le) hy.2.2

end EMClassification
#print axioms EMClassification.horizon_corner_positive_label_relatively_closed
