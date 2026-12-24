import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace EMClassification.PairedFlux

noncomputable def W1 (δ x : ℝ) : ℝ := 2*(1-δ) - 3*(1-δ)^2 + x
noncomputable def iStar (δ x : ℝ) : ℝ := δ^2 + 2*(1+δ)*x
noncomputable def capitalT (δ x : ℝ) : ℝ := (5+4*x+20*W1 δ x+60*δ^2)/16
noncomputable def uniformMargin (δ x : ℝ) : ℝ :=
  capitalT δ x - 4*W1 δ x/3 - 5*δ*iStar δ x/3

theorem margin_at_zero (δ : ℝ) (h₀ : 0 < δ) (h₁ : δ < 1) :
    1/48 < uniformMargin δ 0 := by
  have q : 0 ≤ δ^2*(4-5*δ/3) := mul_nonneg (sq_nonneg δ) (by linarith)
  have e : uniformMargin δ 0 = 19/48-δ/3+δ^2*(4-5*δ/3) := by
    unfold uniformMargin capitalT W1 iStar
    ring
  rw [e]
  linarith

theorem cubic_upper (δ : ℝ) (h₀ : 0 < δ) (h₁ : δ < 1) :
    δ^3*(2*δ-1) ≤ 2*(δ-1/4)^2 := by
  by_cases hs : 2*δ-1 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h₀.le 3) hs).trans
      (mul_nonneg (by norm_num) (sq_nonneg _))
  · have g : δ^3 ≤ δ := by
      have ha : δ^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1+δ by linarith)]
      have hm := mul_le_mul_of_nonneg_right ha h₀.le
      nlinarith only [hm]
    have hc := mul_le_mul_of_nonneg_right g (le_of_lt (lt_of_not_ge hs))
    nlinarith only [hc]

theorem margin_at_right (δ : ℝ) (h₀ : 0 < δ) (h₁ : δ < 1) :
    1/48 < uniformMargin δ ((1-δ)^2) := by
  have e : uniformMargin δ ((1-δ)^2) - 1/48 =
      13/24-4*δ+15*δ^2/2-5*δ^3*(2*δ-1)/3 := by
    unfold uniformMargin capitalT W1 iStar
    ring
  have q : 0 ≤ (5*δ-7/5)^2 := sq_nonneg _
  have c := cubic_upper δ h₀ h₁
  nlinarith only [e,q,c]

/-- The source's quantitative margin survives all redshift values x,
    with no substitution for the paired switching threshold. -/
theorem source_uniform_margin (δ x : ℝ) (h₀ : 0 < δ) (h₁ : δ < 1)
    (hx : 0 ≤ x) (hxr : x ≤ (1-δ)^2) : 1/48 < uniformMargin δ x := by
  let R : ℝ := (1-δ)^2
  have hR : 0 < R := sq_pos_of_pos (by linarith)
  let u : ℝ := x/R
  have u0 : 0 ≤ u := div_nonneg hx hR.le
  have u1 : u ≤ 1 := (div_le_iff₀ hR).mpr (by simpa [R] using hxr)
  have eu : u*R = x := div_mul_cancel₀ _ hR.ne'
  have aff : uniformMargin δ (u*R) =
      (1-u)*uniformMargin δ 0 + u*uniformMargin δ R := by
    unfold uniformMargin capitalT W1 iStar
    ring
  rw [eu] at aff
  have l := margin_at_zero δ h₀ h₁
  have r : 1/48 < uniformMargin δ R := margin_at_right δ h₀ h₁
  by_cases hU : u = 0
  · simpa [aff,hU] using l
  · have up : 0 < u := lt_of_le_of_ne u0 (Ne.symm hU)
    have cL := mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr u1)
    have cR := mul_lt_mul_of_pos_left r up
    linarith only [aff,cL,cR]

/-- Exact upper coefficient in the source, needed with the second
    completed square to get H(t) ≤ 195 ℱ. -/
theorem paper_T_upper (δ x : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (hxr : x ≤ (1-δ)^2) : capitalT δ x ≤ 65/16 := by
  have eq : capitalT δ x = -15/16+5*δ+3*x/2 := by
    unfold capitalT W1
    ring
  have sq := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  rw [eq]
  nlinarith only [sq,h₁,hxr]
end EMClassification.PairedFlux
-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.PairedFlux.margin_at_zero
#print axioms EMClassification.PairedFlux.cubic_upper
#print axioms EMClassification.PairedFlux.margin_at_right
#print axioms EMClassification.PairedFlux.source_uniform_margin
#print axioms EMClassification.PairedFlux.paper_T_upper
