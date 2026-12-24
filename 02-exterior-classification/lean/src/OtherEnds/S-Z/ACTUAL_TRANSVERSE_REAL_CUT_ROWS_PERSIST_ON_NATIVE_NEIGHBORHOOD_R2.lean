import TOD6_OTHER_END_ACTUAL_CORNER_NOT_ONE_ACTIVE_GERM
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Two independent rows of the same genuine cut fields stay independent
at all nearby points. This supplies their original ordinary-vs-corner
test without choosing any unrelated coordinate chart. -/
theorem other_end_actual_true_two_cut_rows_keep_their_genuine_double_zero_test
    (f g : SpaceModel → ℝ) (x u w : SpaceModel)
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (h₁ : fderiv ℝ f x u=1) (h₂ : fderiv ℝ g x u=0) (h₃ : fderiv ℝ g x w=1) :
    ∀ᶠ y in 𝓝 x, ∃ u' w' : SpaceModel,
      fderiv ℝ f y u'=1 ∧ fderiv ℝ g y u'=0 ∧ fderiv ℝ g y w'=1 := by
  let D (y : SpaceModel) := fderiv ℝ f y u*fderiv ℝ g y w-fderiv ℝ f y w*fderiv ℝ g y u
  have hF (v : SpaceModel) : ContinuousAt (fun y => fderiv ℝ f y v) x :=
    (show ContDiffAt ℝ 0 (fderiv ℝ f) x from
      (show ContDiffAt ℝ (0+1) f x from by simpa using hf).fderiv_right_succ).continuousAt.clm_apply continuousAt_const
  have hG (v : SpaceModel) : ContinuousAt (fun y => fderiv ℝ g y v) x :=
    (show ContDiffAt ℝ 0 (fderiv ℝ g) x from
      (show ContDiffAt ℝ (0+1) g x from by simpa using hg).fderiv_right_succ).continuousAt.clm_apply continuousAt_const
  have hD : ContinuousAt D x := ((hF u).mul (hG w)).sub ((hF w).mul (hG u))
  have hD0 : D x = 1 := by simp [D,h₁,h₂,h₃]
  have hdNe : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hD.eventually_ne (hD0.trans_ne one_ne_zero)
  have hwNe : ∀ᶠ y in 𝓝 x, fderiv ℝ g y w ≠ 0 := (hG w).eventually_ne (h₃.trans_ne one_ne_zero)
  filter_upwards [hdNe,hwNe] with y hd hw
  let u' := (D y)⁻¹ • ((fderiv ℝ g y w) • u-(fderiv ℝ g y u) • w)
  let w' := (fderiv ℝ g y w)⁻¹ • w
  refine ⟨u',w',?_,?_,?_⟩
  · change fderiv ℝ f y ((D y)⁻¹ • ((fderiv ℝ g y w) • u-(fderiv ℝ g y u) • w)) = 1
    simp only [map_smul,map_sub,smul_eq_mul]
    have eq : fderiv ℝ g y w*fderiv ℝ f y u-fderiv ℝ g y u*fderiv ℝ f y w=D y := by dsimp [D]; ring
    rw [eq,inv_mul_cancel₀ hd]
  · simp only [u',map_smul,map_sub,smul_eq_mul]
    ring
  · simp [w',map_smul,smul_eq_mul,hw]

end
end EMClassification
#print axioms EMClassification.other_end_actual_true_two_cut_rows_keep_their_genuine_double_zero_test
