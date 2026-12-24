import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- With zero surface gravity the scaled time-normal rows in the genuine
Gaussian chart are [f,1,h; 1,0,0; h,0,γ]. On the clock v+a/r, the
spatial normal column is the same radial column plus a times the original
time column. A uniform positive screen and bounded original rows give a
uniform spacelike price on the resulting *same* spatial block. -/
theorem c30rTod5_a_uniform_physical_screen_and_bounded_gaussian_rows_make_the_same_power_clock_spatial_block_uniformly_positive
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X→ℝ) (h : X→E→L[ℝ]ℝ) (γ : X→E→L[ℝ]E→L[ℝ]ℝ)
    (c F H : ℝ) (cp : 0<c) (F₀ : 0≤F) (H₀ : 0≤H)
    (fB : ∀ x,|f x|≤F) (hB : ∀ x,‖h x‖≤H)
    (γp : ∀ x y,c*‖y‖^2≤γ x y y) :
    ∃ a>0, a≤1 ∧ ∃ m>0, ∀ x (b:ℝ) (y:E),
      m*‖(b,y)‖^2 ≤
        (2*a+a^2*f x)*b^2+2*a*b*h x y+γ x y y := by
  let d := 1+2*F+4*H^2
  have dp : 0<d:=by dsimp [d];positivity
  let a := min (1/d) (c/d)
  have ap : 0<a := lt_min (div_pos zero_lt_one dp) (div_pos cp dp)
  have a₀ : a≤1/d:=min_le_left _ _
  have a₁ : a≤c/d:=min_le_right _ _
  have ad₀ : a*d≤1:=(le_div_iff₀ dp).mp a₀
  have ad₁ : a*d≤c:=(le_div_iff₀ dp).mp a₁
  have a1 : a≤1 := by
    have h := mul_le_mul_of_nonneg_left (show 1≤d by dsimp [d]; linarith only [F₀,sq_nonneg H]) ap.le
    exact (by simpa only [mul_one] using h.trans ad₀)
  have af : a*F≤1/2:=by
    have u := mul_le_mul_of_nonneg_left (show 2*F≤d by dsimp [d]; nlinarith only [sq_nonneg H]) ap.le
    nlinarith only [u,ad₀]
  have ah : 2*a*H^2≤c/2:=by
    have u := mul_le_mul_of_nonneg_left (show 4*H^2≤d by dsimp [d]; linarith only [F₀]) ap.le
    nlinarith only [u,ad₁]
  let m := min a (c/2)
  refine ⟨a,ap,a1,m,lt_min ap (half_pos cp),?_⟩
  intro x b y
  have m₀ : 0≤m := (lt_min ap (half_pos cp)).le
  have b1 : m*|b|^2≤a*b^2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg b)
  have y1 : m*‖y‖^2≤(c/2)*‖y‖^2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have lb : m*‖(b,y)‖^2≤a*b^2+(c/2)*‖y‖^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    rcases le_total |b| ‖y‖ with le|le
    · rw [max_eq_right le]
      exact y1.trans (le_add_of_nonneg_left (mul_nonneg ap.le (sq_nonneg _)))
    · rw [max_eq_left le]
      exact b1.trans (le_add_of_nonneg_right (mul_nonneg (half_pos cp).le (sq_nonneg _)))
  have hpy : |h x y|≤H*‖y‖ := by
    rw [←Real.norm_eq_abs]
    exact ((h x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have h2 : (h x y)^2≤H^2*‖y‖^2 := by
    have rp:0≤H*‖y‖:=mul_nonneg H₀ (norm_nonneg _)
    have sc:=mul_le_mul hpy hpy (abs_nonneg _) rp
    rw [←pow_two,sq_abs,←pow_two,mul_pow] at sc
    exact sc
  have hei : 2*b*h x y≥ -(b^2/2+2*(h x y)^2) := by
    nlinarith only [sq_nonneg (b+2*h x y)]
  have fp : 3*a/2≤2*a+a^2*f x := by
    have hF:=mul_le_mul_of_nonneg_left (neg_le_of_abs_le (fB x)) (sq_nonneg a)
    have k:=mul_le_mul_of_nonneg_left af ap.le
    nlinarith only [hF,k]
  have b₀ := mul_le_mul_of_nonneg_right fp (sq_nonneg b)
  have by₀ := mul_le_mul_of_nonneg_left hei ap.le
  have yr := mul_le_mul_of_nonneg_left h2 (show 0≤2*a by positivity)
  have sl := mul_le_mul_of_nonneg_right ah (sq_nonneg ‖y‖)
  refine lb.trans ?_
  nlinarith only [b₀,by₀,yr,sl,γp x y]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_uniform_physical_screen_and_bounded_gaussian_rows_make_the_same_power_clock_spatial_block_uniformly_positive