import TOD6_HORIZON_GENERATOR_INFINITE_BRANCH_FINITE_CONTACT_DEADLINE_R2
import Mathlib.Analysis.Calculus.MeanValue

open Set MeasureTheory
namespace EMClassification

/-- The same screen coordinate reconstructed from its actual velocity,
    with no identification of a second scalar solution. -/
theorem horizon_actual_infinite_branch_screen_integral
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : B) (a b m : ℝ) (_hab : a ≤ b) (u : ℝ → ℝ) (hu : Continuous u)
    (β : ℝ → B) (hβ : ContinuousOn β (Icc a b)) (h₀ : β a = m • e)
    (hD : ∀ t ∈ Ico a b, HasDerivAt β ((-u t) • e) t) :
    ∀ t ∈ Icc a b, β t = (m - ∫ s in a..t, u s) • e := by
  let R := fun t => m - ∫ s in a..t, u s
  have hR (t : ℝ) : HasDerivAt R (-u t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable a t)
      (hu.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp))
      hu.continuousAt).const_sub m
  let Z := fun t => β t - R t • e
  have hZ : ContinuousOn Z (Icc a b) :=
    hβ.sub ((continuous_iff_continuousAt.mpr (fun t => (hR t).continuousAt)).continuousOn.smul continuousOn_const)
  have hDz : ∀ t ∈ Ico a b, HasDerivWithinAt Z 0 (Ici t) t := by
    intro t ht
    have heq : (β - fun y => R y • e) = Z := by funext y; rfl
    rw [← heq]
    simpa only [sub_self] using ((hD t ht).sub ((hR t).smul_const e)).hasDerivWithinAt (s := Ici t)
  have hZa : Z a = 0 := by simp [Z,R,h₀]
  intro t ht
  have hg : Z t = Z a := constant_of_has_deriv_right_zero hZ hDz t ht
  rw [hZa] at hg
  exact sub_eq_zero.mp hg

end EMClassification
#print axioms EMClassification.horizon_actual_infinite_branch_screen_integral