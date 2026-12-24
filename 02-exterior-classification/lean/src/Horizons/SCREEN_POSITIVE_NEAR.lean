import RAY_ACTUAL_GRAM_SCREEN_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- The two-dimensional screen determinant is positive on a true
neighborhood of the exponentially parametrized center, where
the limiting screen pair is orthonormal. -/
theorem horizon_screen_gram_positive_near_center
    {X : Type*} [TopologicalSpace X] {x : X}
    {a b d : X → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hd : ContinuousAt d x)
    (h₁ : a x = 1) (h₂ : b x = 0) (h₃ : d x = 1) :
    ∀ᶠ y in 𝓝 x, 0 < rayGramDet (a y) (b y) (d y) := by
  have h : ContinuousAt (fun y => a y*d y-b y*b y) x :=
    (ha.mul hd).sub (hb.mul hb)
  have hVal : a x*d x-b x*b x ∈ Ioi (0:ℝ) := by
    change 0 < a x*d x-b x*b x
    rw [h₁,h₂,h₃]
    norm_num
  exact h.tendsto.eventually (isOpen_Ioi.mem_nhds hVal)

end EMClassification
#print axioms EMClassification.horizon_screen_gram_positive_near_center

