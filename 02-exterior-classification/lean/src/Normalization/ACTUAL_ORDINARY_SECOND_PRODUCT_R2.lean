import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordinary two-derivative product rule used on the exact
normalized stationary lapse and inverse spatial metric. A first
derivative equality is differentiated as a genuine germ. -/
namespace EMClassification
open Filter Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4110
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normActualOrdinaryPartial (f : E→ℝ) (w : E) (x : E) : ℝ := fderiv ℝ f x w

theorem norm_actual_ordinary_partial_mul (f g : E→ℝ) (x w : E)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) :
    normActualOrdinaryPartial (fun y=>f y*g y) w x=
      normActualOrdinaryPartial f w x*g x+f x*normActualOrdinaryPartial g w x := by
  have H := congrArg (fun L:E→L[ℝ]ℝ=>L w) (fderiv_fun_mul F G)
  simp only [add_apply,smul_apply,smul_eq_mul] at H
  unfold normActualOrdinaryPartial
  exact H.trans (by ring)

theorem norm_actual_ordinary_partial_add (f g : E→ℝ) (x w : E)
    (F : DifferentiableAt ℝ f x) (G : DifferentiableAt ℝ g x) :
    normActualOrdinaryPartial (fun y=>f y+g y) w x=
      normActualOrdinaryPartial f w x+normActualOrdinaryPartial g w x := by
  have H := congrArg (fun L:E→L[ℝ]ℝ=>L w) (fderiv_fun_add F G)
  simpa only [normActualOrdinaryPartial, add_apply] using H

theorem norm_actual_ordinary_partial_C1 (f : E→ℝ) (x w : E) (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (normActualOrdinaryPartial f w) x :=
  (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x
    ((h.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))

theorem norm_actual_ordinary_second_partial_mul (f g : E→ℝ) (x u v : E)
    (F : ContDiffAt ℝ 2 f x) (G : ContDiffAt ℝ 2 g x) :
    let P := normActualOrdinaryPartial
    P (P (fun y=>f y*g y) u) v x=
      P (P f u) v x*g x+P f u x*P g v x+
        P f v x*P g u x+f x*P (P g u) v x := by
  intro P
  have f₀ := F.differentiableAt (by decide)
  have g₀ := G.differentiableAt (by decide)
  have f₁ := norm_actual_ordinary_partial_C1 f x u F
  have g₁ := norm_actual_ordinary_partial_C1 g x u G
  have eventually :
      P (fun y=>f y*g y) u=ᶠ[𝓝 x] (fun y=>P f u y*g y+f y*P g u y) := by
    filter_upwards [F.eventually (by decide),G.eventually (by decide)] with y f₂ g₂
    exact norm_actual_ordinary_partial_mul f g y u (f₂.differentiableAt (by decide)) (g₂.differentiableAt (by decide))
  have fEq : P (P (fun y=>f y*g y) u) v x=
      P (fun y=>P f u y*g y+f y*P g u y) v x :=
    congrArg (fun L:E→L[ℝ]ℝ=>L v) eventually.fderiv_eq
  have s := norm_actual_ordinary_partial_add (fun y=>P f u y*g y) (fun y=>f y*P g u y)
    x v (f₁.mul g₀) (f₀.mul g₁)
  have A := norm_actual_ordinary_partial_mul (P f u) g x v f₁ g₀
  have B := norm_actual_ordinary_partial_mul f (P g u) x v f₀ g₁
  change P (fun y=>P f u y*g y+f y*P g u y) v x=
    P (fun y=>P f u y*g y) v x+P (fun y=>f y*P g u y) v x at s
  change P (fun y=>P f u y*g y) v x=P (P f u) v x*g x+P f u x*P g v x at A
  change P (fun y=>f y*P g u y) v x=P f v x*P g u x+f x*P (P g u) v x at B
  rw [fEq,s,A,B]
  ring

theorem norm_actual_ordinary_second_product_uniform_price
    (f g : E→ℝ) (x u v : E) (F : ContDiffAt ℝ 2 f x) (G : ContDiffAt ℝ 2 g x)
    (A B w e : ℝ) (a : 0≤A) (b : 0≤B) (w0 : 0≤w) (e0 : 0≤e) (we : w^2≤e)
    (f₀ : |f x|≤A) (g₀ : |g x|≤B)
    (fᵤ : |normActualOrdinaryPartial f u x|≤A*w)
    (fᵥ : |normActualOrdinaryPartial f v x|≤A*w)
    (gᵤ : |normActualOrdinaryPartial g u x|≤B*w)
    (gᵥ : |normActualOrdinaryPartial g v x|≤B*w)
    (f₂ : |normActualOrdinaryPartial (normActualOrdinaryPartial f u) v x|≤A*e)
    (g₂ : |normActualOrdinaryPartial (normActualOrdinaryPartial g u) v x|≤B*e) :
    |normActualOrdinaryPartial (normActualOrdinaryPartial (fun y=>f y*g y) u) v x|≤4*A*B*e := by
  have P := norm_actual_ordinary_second_partial_mul f g x u v F G
  dsimp only at P
  rw [P]
  have q₁ := mul_le_mul f₂ g₀ (abs_nonneg _) (mul_nonneg a e0)
  have q₂ := mul_le_mul fᵤ gᵥ (abs_nonneg _) (mul_nonneg a w0)
  have q₃ := mul_le_mul fᵥ gᵤ (abs_nonneg _) (mul_nonneg a w0)
  have q₄ := mul_le_mul f₀ g₂ (abs_nonneg _) a
  have Q := mul_le_mul_of_nonneg_left we (mul_nonneg a b)
  -- Use the explicit association on the differentiated scalar.
  let P₁ := normActualOrdinaryPartial (normActualOrdinaryPartial f u) v x*g x
  let P₂ := normActualOrdinaryPartial f u x*normActualOrdinaryPartial g v x
  let P₃ := normActualOrdinaryPartial f v x*normActualOrdinaryPartial g u x
  let P₄ := f x*normActualOrdinaryPartial (normActualOrdinaryPartial g u) v x
  have Z : |P₁+P₂+P₃+P₄|≤|P₁|+|P₂|+|P₃|+|P₄| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  dsimp only [P₁,P₂,P₃,P₄] at Z
  simp only [abs_mul] at Z
  exact Z.trans (by nlinarith only [q₁,q₂,q₃,q₄,Q])

end
end EMClassification
#print axioms EMClassification.norm_actual_ordinary_second_partial_mul
#print axioms EMClassification.norm_actual_ordinary_second_product_uniform_price

