import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The two original inner model collars have radial current
(a p / \sqrt{1-d p^2}\), up to the same strictly positive angular density.
This is its actual inverse on the future spacelike branch. -/
def c30rTod5RoundedSlopeOfSignedRadialCurrent (a d q : ℝ) : ℝ :=
  q / Real.sqrt (a^2+d*q^2)

theorem c30rTod5_the_model_radial_slope_from_its_own_flux_is_spacelike_and_reads_the_literal_flux
    (a d q : ℝ) (a₀ : 0<a) (d₀ : 0≤d) :
    let p := c30rTod5RoundedSlopeOfSignedRadialCurrent a d q
    0<1-d*p^2 ∧
      a*p/Real.sqrt (1-d*p^2)=q ∧ |p|≤|q|/a := by
  intro p
  let z := a^2+d*q^2
  have Z : 0<z := by dsimp only [z]; positivity
  have R : 0<Real.sqrt z := Real.sqrt_pos.2 Z
  have P : p=q/Real.sqrt z := rfl
  have E : 1-d*p^2=a^2/z := by
    rw [P,div_pow,Real.sq_sqrt Z.le]
    field_simp [Z.ne']
    dsimp only [z]
    ring
  have ae : a≤Real.sqrt z := by
    have aa : a^2≤z := le_add_of_nonneg_right (mul_nonneg d₀ (sq_nonneg _))
    simpa only [Real.sqrt_sq a₀.le] using Real.sqrt_le_sqrt aa
  refine ⟨?_,?_,?_⟩
  · rw [E]
    exact div_pos (sq_pos_of_pos a₀) Z
  · rw [E,Real.sqrt_div (sq_nonneg a),Real.sqrt_sq a₀.le,P]
    field_simp [a₀.ne',R.ne']
  · rw [P,abs_div,abs_of_pos R]
    exact div_le_div_of_nonneg_left (abs_nonneg _) a₀ ae

/-- Taper the upper barrier by its current, not by its height. Near the
physical doubled join use the true odd signed linear current; farther in
the exact model keep the unchanged power barrier current. Both pieces can
then be joined with strictly negative derivative everywhere, including
the signed seam. This replaces the nonpositive derivative atom with a
strict smooth comparison on the original collar. -/
theorem c30rTod5_the_actual_rounded_model_current_has_one_strict_smooth_join_to_its_true_power_current
    (c l b : ℝ→ℝ) (x dc dl db : ℝ)
    (hc : HasDerivAt c dc x) (hl : HasDerivAt l dl x) (hb : HasDerivAt b db x)
    (c₀ : 0≤c x) (c₁ : c x≤1) (dc₀ : 0≤dc) (dl₀ : dl<0) (db₀ : db<0)
    (b_le : b x≤l x) :
    let q := fun r=>(1-c r)*l r+c r*b r
    let dq := (1-c x)*dl+c x*db+dc*(b x-l x)
    HasDerivAt q dq x ∧ dq<0 ∧ b x ≤ q x ∧ q x ≤ l x := by
  intro q dq
  have C : HasDerivAt (fun r=>1-c r) (0-dc) x :=
    HasDerivAt.sub (hasDerivAt_const x (1:ℝ)) hc
  have H := (C.mul hl).add (hc.mul hb)
  change HasDerivAt (fun r=>(1-c r)*l r+c r*b r) _ x at H
  have E : (0-dc)*l x+(1-c x)*dl+(dc*b x+c x*db)=dq := by dsimp only [dq]; ring
  have hD : HasDerivAt q dq x := by rwa [E] at H
  have j : dc*(b x-l x)≤0 := mul_nonpos_of_nonneg_of_nonpos dc₀ (sub_nonpos.mpr b_le)
  have strict : (1-c x)*dl+c x*db<0 := by
    by_cases s : 0<c x
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c₁) dl₀.le)
        (mul_neg_of_pos_of_neg s db₀)
    · have t : c x=0 := le_antisymm (le_of_not_gt s) c₀
      simpa only [t,sub_zero,one_mul,zero_mul,add_zero] using dl₀
  refine ⟨hD,add_neg_of_neg_of_nonpos strict j,?_,?_⟩
  · change b x≤(1-c x)*l x+c x*b x
    nlinarith only [mul_nonneg (sub_nonneg.mpr c₁) (sub_nonneg.mpr b_le)]
  · change (1-c x)*l x+c x*b x≤l x
    nlinarith only [mul_nonneg c₀ (sub_nonneg.mpr b_le)]

/-- On the same signed plateau, the positive radial coefficients are even
and the strict current is odd. Hence the spacelike height slope is odd.
The radial graph is smooth across the join in the original signed coordinate;
no singular weak contribution is introduced by selecting this barrier. -/
theorem c30rTod5_the_same_signed_model_current_uses_the_original_even_metric_to_keep_the_height_slope_odd
    (S : Set ℝ) (a d q : ℝ→ℝ)
    (aC : ContDiffOn ℝ ∞ a S) (dC : ContDiffOn ℝ ∞ d S) (qC : ContDiffOn ℝ ∞ q S)
    (a₀ : ∀ x∈S,0<a x) (d₀ : ∀ x∈S,0≤d x)
    (ea : ∀ x∈S,a (-x)=a x) (ed : ∀ x∈S,d (-x)=d x) (eq : ∀ x∈S,q (-x)= -q x) :
    let p := fun x=>c30rTod5RoundedSlopeOfSignedRadialCurrent (a x) (d x) (q x)
    ContDiffOn ℝ ∞ p S ∧ ∀ x∈S,
      p (-x)= -p x ∧ 0<1-d x*(p x)^2 ∧
      a x*p x/Real.sqrt (1-d x*(p x)^2)=q x ∧ |p x|≤|q x|/a x := by
  intro p
  let D := fun x=>a x^2+d x*q x^2
  have D₀ (x : ℝ) (X : x∈S) : 0<D x := by
    dsimp only [D]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (a₀ x X)) (mul_nonneg (d₀ x X) (sq_nonneg _))
  have DC : ContDiffOn ℝ ∞ D S := (aC.pow 2).add (dC.mul (qC.pow 2))
  have RC : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (D x)) S :=
    DC.sqrt (fun x X=>(D₀ x X).ne')
  have Cp : ContDiffOn ℝ ∞ p S := qC.div RC (fun x X=>(Real.sqrt_pos.2 (D₀ x X)).ne')
  refine ⟨Cp,fun x X=>⟨?_,?_⟩⟩
  · change c30rTod5RoundedSlopeOfSignedRadialCurrent (a (-x)) (d (-x)) (q (-x)) =
      -c30rTod5RoundedSlopeOfSignedRadialCurrent (a x) (d x) (q x)
    rw [ea x X,ed x X,eq x X]
    simp only [c30rTod5RoundedSlopeOfSignedRadialCurrent,neg_sq,neg_div]
  · exact c30rTod5_the_model_radial_slope_from_its_own_flux_is_spacelike_and_reads_the_literal_flux
      (a x) (d x) (q x) (a₀ x X) (d₀ x X)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_rounded_model_current_has_one_strict_smooth_join_to_its_true_power_current
#print axioms EMClassification.Tod4.c30rTod5_the_same_signed_model_current_uses_the_original_even_metric_to_keep_the_height_slope_odd
