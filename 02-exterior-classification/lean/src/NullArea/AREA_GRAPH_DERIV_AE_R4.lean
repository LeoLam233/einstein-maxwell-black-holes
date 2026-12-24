import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

/-- The two written graph heights have equal line derivatives almost
everywhere on their coincidence set. A comparison up to null sets in
an ambient open neighborhood is not required. -/
theorem graph_line_deriv_ae_eq {S : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (he : EqOn f g S)
    (hf : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ f x)
    (hg : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ g x) :
    deriv f =ᵐ[volume.restrict S] deriv g := by
  let C := {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥}
  have hC : C.Countable := countable_setOfPred_isolated_right_within
  have hCae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ C := by
    rw [ae_iff]
    have heC : {x | ¬ x ∉ C} = C := by ext x; simp
    rw [heC]
    exact hC.measure_zero _
  filter_upwards [hf,hg,ae_restrict_mem hS,ae_restrict_of_ae hCae] with x hfx hgx hx hxC
  have hNontrivial : (𝓝[S ∩ Ioi x] x).NeBot := neBot_iff.2 (fun h => hxC ⟨hx,h⟩)
  have hsub : SDiff.sdiff (S ∩ Ioi x) ({x} : Set ℝ) = (S ∩ Ioi x) := by simp
  have hUD : UniqueDiffWithinAt ℝ (S ∩ Ioi x) x := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin,hsub]
    exact hNontrivial
  have hF : HasDerivWithinAt f (deriv f x) (S ∩ Ioi x) x := hfx.hasDerivAt.hasDerivWithinAt
  have hG : HasDerivWithinAt f (deriv g x) (S ∩ Ioi x) x :=
    hgx.hasDerivAt.hasDerivWithinAt.congr (fun _ hy => he hy.1) (he hx)
  apply UniqueDiffWithinAt.eq_deriv _ _ hF hG
  exact hUD

end EMClassification

#print axioms EMClassification.graph_line_deriv_ae_eq
