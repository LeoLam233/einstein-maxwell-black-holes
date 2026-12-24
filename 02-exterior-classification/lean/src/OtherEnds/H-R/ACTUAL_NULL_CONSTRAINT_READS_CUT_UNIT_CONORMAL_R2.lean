import TOD6_OTHER_END_ACTUAL_TRANSVERSE_CUT_DEFINING_FUNCTION_R7
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull the *same* ambient null defining function back to the real
spacelike cut immersion. Inward sign is still carried by κ; future
orientation fixes the Lorentz normalization, not the level inequality.
The two actual boundary functions can run through this lemma with the
same cut derivative and same metric. -/
theorem other_end_actual_null_constraint_reads_cut_unit_conormal
    (i : X → V) (x : X) (h : V → ℝ)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (G : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u)
    (n k : V) (κ : ℝ)
    (hi : DifferentiableAt ℝ i x) (hh : DifferentiableAt ℝ h (i x))
    (hn : B n n = -1) (hnJ : ∀ w, B n (fderiv ℝ i x w) = 0)
    (hG : ∀ v w, B (fderiv ℝ i x v) (fderiv ℝ i x w) = G v w)
    (hSplit : ∃ v, k = (-B n k) • n + fderiv ℝ i x v)
    (hnk : B n k = -1) (hk : B k k = 0)
    (hd : ∀ w, fderiv ℝ h (i x) w = κ * B k w) :
    ∃ v : X, G v v = 1 ∧ k = n + fderiv ℝ i x v ∧
      ∀ w : X, fderiv ℝ (h ∘ i) x w = κ * G v w := by
  obtain ⟨v,hv⟩ := hSplit
  rw [hnk,neg_neg,one_smul] at hv
  have hOrth' (w : X) : B (fderiv ℝ i x w) n = 0 := (hB _ _).trans (hnJ w)
  have h1 : G v v = 1 := by
    have h' := hk
    rw [hv] at h'
    simp only [map_add,add_apply,hn,hnJ,hOrth',hG,add_zero,zero_add] at h'
    linarith
  refine ⟨v,h1,hv,?_⟩
  intro w
  have hChain := (hh.hasFDerivAt.comp x hi.hasFDerivAt).fderiv
  rw [hChain,ContinuousLinearMap.comp_apply,hd,hv]
  simp only [map_add,add_apply,hnJ,hG,zero_add]

end
end EMClassification
#print axioms EMClassification.other_end_actual_null_constraint_reads_cut_unit_conormal



