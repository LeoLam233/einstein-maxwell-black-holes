import C30RTod5TheUnchangedGaussianMetricPaysAnIntrinsicSpatialGapInTheSamePowerClock

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- In the actual positive-gravity Gaussian tube put `ρ²=2r/κ`.
At fixed co-rotating time its radial column is
`(κρ)⁻¹ ∂v + κρ ∂r`. The spatial quadratic expression in those
same three original columns is
`(1+ρ² f/4)b² + ρ b h(y) + γ(y,y)`.
This bound is uniform simultaneously in all original angle rooms
once their actual screen has a uniform positive lower bound. -/
theorem c30rTod5_the_native_positive_gravity_clock_spatial_block_has_one_uniform_positive_lower_bound_from_its_original_bounded_gaussian_rows
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X→ℝ) (h : X→E→L[ℝ]ℝ) (γ : X→E→L[ℝ]E→L[ℝ]ℝ)
    (c F H : ℝ) (cp:0<c) (F₀:0≤F) (H₀:0≤H)
    (fB:∀x,|f x|≤F) (hB:∀x,‖h x‖≤H)
    (sp:∀x y,c*‖y‖^2≤γ x y y) :
    ∃ ε>0, ∃ d>0,∀ x (ρ b:ℝ) (y:E),0<ρ→ρ≤ε→
      d*‖(b,y)‖^2 ≤ (1+ρ^2*f x/4)*b^2+ρ*b*h x y+γ x y y := by
  let P := 1+F+2*H^2
  have Pp : 0<P := by dsimp only [P]; positivity
  let ε := min (1/P) (c/P)
  have ep : 0<ε := lt_min (div_pos zero_lt_one Pp) (div_pos cp Pp)
  let d := min (1/2:ℝ) (c/2)
  have dp : 0<d := lt_min (by norm_num) (half_pos cp)
  refine ⟨ε,ep,d,dp,?_⟩
  intro x ρ b y rp rr
  have p₁ : ρ*P≤1 := (le_div_iff₀ Pp).mp (rr.trans (min_le_left _ _))
  have p₂ : ρ*P≤c := (le_div_iff₀ Pp).mp (rr.trans (min_le_right _ _))
  have r₁ : ρ≤1 := by
    have v := mul_le_mul_of_nonneg_left (show 1≤P by dsimp only [P];nlinarith only [F₀,sq_nonneg H]) rp.le
    simpa only [mul_one] using v.trans p₁
  have r₂ : ρ^2≤ρ := by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr r₁)]
  have fρ : ρ^2*F≤1 := by
    refine (mul_le_mul_of_nonneg_right r₂ F₀).trans ?_
    exact (mul_le_mul_of_nonneg_left (show F≤P by dsimp only [P];nlinarith only [sq_nonneg H]) rp.le).trans p₁
  have hρ : ρ^2*H^2≤c/2 := by
    have v := (mul_le_mul_of_nonneg_right r₂ (sq_nonneg H)).trans
      (mul_le_mul_of_nonneg_left (show H^2≤P/2 by dsimp only [P];linarith only [F₀]) rp.le)
    nlinarith only [v,p₂]
  have hpy : |h x y|≤H*‖y‖ := by
    rw [←Real.norm_eq_abs]
    exact ((h x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hsq : (h x y)^2≤H^2*‖y‖^2 := by
    have e:=mul_le_mul hpy hpy (abs_nonneg _) (mul_nonneg H₀ (norm_nonneg _))
    rwa [←pow_two,sq_abs,←pow_two,mul_pow] at e
  have negf := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (fB x)) (sq_nonneg ρ)
  have Fb : ((3/4:ℝ)*b^2)≤(1+ρ^2*f x/4)*b^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [fρ,negf]) (sq_nonneg b)
  have hb : ρ*b*h x y≥ -(b^2/4+ρ^2*(h x y)^2) := by
    nlinarith only [sq_nonneg (b/2+ρ*h x y)]
  have yh : ρ^2*(h x y)^2≤(c/2)*‖y‖^2 := by
    calc
      _≤ρ^2*(H^2*‖y‖^2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg ρ)
      _=(ρ^2*H^2)*‖y‖^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
  have D : d*‖(b,y)‖^2≤b^2/2+(c/2)*‖y‖^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    rcases le_total |b| ‖y‖ with h|h
    · rw [max_eq_right h]
      have l:=mul_le_mul_of_nonneg_right (show d≤c/2 from min_le_right _ _) (sq_nonneg ‖y‖)
      linarith only [l,sq_nonneg b]
    · rw [max_eq_left h,sq_abs]
      have l:=mul_le_mul_of_nonneg_right (show d≤1/2 from min_le_left _ _) (sq_nonneg b)
      exact l.trans (by linarith only [mul_nonneg (half_pos cp).le (sq_nonneg ‖y‖)])
  exact D.trans (by linarith only [Fb,hb,yh,sp x y])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_positive_gravity_clock_spatial_block_has_one_uniform_positive_lower_bound_from_its_original_bounded_gaussian_rows
