import integration_tod3.PairedFluxCoercivity
import integration_tod3.PairedFluxDoubleSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! C30R L4671–4757: keep the b and Cartesian-shift coefficients
separate until the positive uniform margin, and consume that margin
in both of the manuscript's distinct completed-square conclusions. -/
namespace EMClassification.PairedFlux

noncomputable section

def Ib (δ u x : ℝ) : ℝ := δ^2+4*(1-(4/5)*(1-δ))*x+(1+u/25)*x^2
def IX (δ u x : ℝ) : ℝ := x*((1-2*(1-δ))^2+u*(3*δ^2-2*x/5))

theorem source_collect_Ib (δ x u : ℝ) (hu : 0 ≤ u) :
    let D := dAtThreshold δ (u/2) x
    let μ := u/(1+u)
    let At := 1+(4/5)*x
    (μ-1)*D+(1+u)*(1+x-μ*At)^2 = Ib δ u x := by
  have J : 1+u≠0 := by linarith
  dsimp [dAtThreshold,Ib]
  field_simp [J]; ring

theorem source_collect_IX (δ x u : ℝ) (hu : 0 ≤ u) :
    let D := dAtThreshold δ (u/2) x
    let μ := u/(1+u)
    let At := 1+(4/5)*x
    x*(μ*D+(1+u)*(1-2*(1-δ)+μ*At)^2)=IX δ u x := by
  have J : 1+u≠0 := by linarith
  dsimp [dAtThreshold,IX]
  field_simp [J]; ring

theorem source_Ib_dominated {δ u x : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (u₀ : 0 ≤ u) (u₂ : u ≤ 2) (x₀ : 0 ≤ x) (x₁ : x ≤ (1-δ)^2) :
    Ib δ u x ≤ iStar δ x := by
  have R : 0 ≤ (1+u/25) := by linarith
  have X : (1+u/25)*x ≤ (27/25)*(1-δ)^2 :=
    mul_le_mul (by linarith) x₁ x₀ (by norm_num)
  have X' := mul_le_mul_of_nonneg_right X x₀
  have m : 0 ≤ 3*(1-δ)*(10-9*(1-δ))/25 := by
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have m' := mul_nonneg m x₀
  unfold Ib iStar
  nlinarith only [X',m']

theorem source_IX_dominated {δ u x : ℝ} (hd : 0 ≤ δ)
    (u₀ : 0 ≤ u) (x₀ : 0 ≤ x) (s : u*δ ≤ 2*(1-δ)) :
    IX δ u x ≤ iStar δ x := by
  have m := mul_le_mul_of_nonneg_right s (show 0 ≤ 3*δ by linarith)
  have pp : (1-2*(1-δ))^2 + u*(3*δ^2-2*x/5) ≤ 3/2 := by
    nlinarith only [m,sq_nonneg (δ-1/2),mul_nonneg u₀ x₀]
  unfold IX iStar
  have h := mul_le_mul_of_nonneg_left pp x₀
  nlinarith only [h,sq_nonneg δ,x₀,mul_nonneg hd x₀]

theorem source_T_exact {δ p n σ : ℝ} (ep : p*δ=1-2*δ) (en : n*δ=σ) :
    1-((4/5)*σ)^2-2*(4/5)*δ*(p-n*σ)=(4/5)^2*capitalT δ (σ^2) := by
  unfold capitalT W1
  nlinarith only [ep,congrArg (fun t : ℝ => t*σ) en]

/-- This receives precisely the vector Cauchy estimate after (4715), not
a newly postulated bound by the completed scalar energy. -/
theorem source_mixed_margin {δ u x H V₂ X₂ b₂ D : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (u₀ : 0 ≤ u) (u₂ : u ≤ 2)
    (x₀ : 0 ≤ x) (x₁ : x ≤ (1-δ)^2) (s : u*δ ≤ 2*(1-δ))
    (hH : 0 ≤ H) (hX : 0 ≤ X₂) (hb : 0 ≤ b₂) (d : 0 < D)
    (W_eq : δ^2*(b₂+X₂)=W1 δ x-u*δ^2)
    (D_low : 3*(W1 δ x-u*δ^2)/(5*δ) ≤ D)
    (v_bound : V₂ ≤ H*(u+4*X₂/3+b₂*(1+Ib δ u x/D)+X₂*IX δ u x/D)) :
    δ^2*V₂ ≤ (capitalT δ x-1/48)*H := by
  have hs : 0 ≤ iStar δ x := by
    unfold iStar
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) x₀)
  have ib := source_Ib_dominated hd.le hd'.le u₀ u₂ x₀ x₁
  have ix := source_IX_dominated hd.le u₀ x₀ s
  have bd1 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ib d.le) hb
  have bd2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ix d.le) hX
  have a1 : u+4*X₂/3+b₂*(1+Ib δ u x/D)+X₂*IX δ u x/D ≤
      u+4*(b₂+X₂)/3+(b₂+X₂)*iStar δ x/D := by
    simp only [add_mul,add_div,mul_div_assoc]
    nlinarith only [bd1,bd2,hb]
  have v2 := v_bound.trans (mul_le_mul_of_nonneg_left a1 hH)
  have wD : (W1 δ x-u*δ^2)/D ≤ 5*δ/3 := by
    have t := (div_le_iff₀ (show 0 < 5*δ by positivity)).mp D_low
    apply (div_le_iff₀ d).mpr
    nlinarith only [t]
  have wD' := mul_le_mul_of_nonneg_right wD hs
  have m := source_uniform_margin δ x hd hd' x₀ x₁
  unfold uniformMargin at m
  have t : δ^2*(u+4*(b₂+X₂)/3+(b₂+X₂)*iStar δ x/D) ≤ capitalT δ x-1/48 := by
    calc
      _ = u*δ^2+4*(W1 δ x-u*δ^2)/3+((W1 δ x-u*δ^2)/D)*iStar δ x := by
        rw [←W_eq]
        ring
      _ ≤ _ := by nlinarith only [wD',m,mul_nonneg u₀ (sq_nonneg δ)]
  calc
    _ ≤ δ^2*(H*(u+4*(b₂+X₂)/3+(b₂+X₂)*iStar δ x/D)) :=
      mul_le_mul_of_nonneg_left v2 (sq_nonneg δ)
    _ = (δ^2*(u+4*(b₂+X₂)/3+(b₂+X₂)*iStar δ x/D))*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t hH

#print axioms source_collect_Ib
#print axioms source_collect_IX
#print axioms source_Ib_dominated
#print axioms source_IX_dominated
#print axioms source_T_exact
#print axioms source_mixed_margin

end
end EMClassification.PairedFlux
