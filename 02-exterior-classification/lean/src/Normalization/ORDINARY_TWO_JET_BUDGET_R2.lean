import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

/-! Same-point two-jet algebra.  Zeroth order is only required
bounded; derivatives retain the two fixed powers. No cost from
a higher derivative or an additional exterior family appears. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4130
set_option maxHeartbeats 2300000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => normActualOrdinaryPartial

structure NormActualTwoJetBudget (f : E→ℝ) (x u v : E) (C w z : ℝ) : Prop where
  reg : ContDiffAt ℝ 2 f x
  val : |f x|≤C
  du : |P f u x|≤C*w
  dv : |P f v x|≤C*w
  second : |P (P f u) v x|≤C*z

theorem NormActualTwoJetBudget.mul
    {f g : E→ℝ} {x u v : E} {A B w z : ℝ} (a : 0≤A) (b : 0≤B)
    (w0 : 0≤w) (z0 : 0≤z) (wz : w^2≤z)
    (F : NormActualTwoJetBudget f x u v A w z) (G : NormActualTwoJetBudget g x u v B w z) :
    NormActualTwoJetBudget (fun y=>f y*g y) x u v (4*A*B) w z := by
  refine ⟨F.reg.mul G.reg,?_,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul F.val G.val (abs_nonneg _) a).trans (by nlinarith only [mul_nonneg a b])
  · rw [norm_actual_ordinary_partial_mul f g x u (F.reg.differentiableAt (by decide))
      (G.reg.differentiableAt (by decide))]
    have Q := abs_add_le (P f u x * g x) (f x * P g u x)
    simp only [abs_mul] at Q
    have q := mul_le_mul F.du G.val (abs_nonneg _) (mul_nonneg a w0)
    have r := mul_le_mul F.val G.du (abs_nonneg _) a
    exact Q.trans (by nlinarith only [q,r,mul_nonneg (mul_nonneg a b) w0])
  · rw [norm_actual_ordinary_partial_mul f g x v (F.reg.differentiableAt (by decide))
      (G.reg.differentiableAt (by decide))]
    have Q := abs_add_le (P f v x * g x) (f x * P g v x)
    simp only [abs_mul] at Q
    have q := mul_le_mul F.dv G.val (abs_nonneg _) (mul_nonneg a w0)
    have r := mul_le_mul F.val G.dv (abs_nonneg _) a
    exact Q.trans (by nlinarith only [q,r,mul_nonneg (mul_nonneg a b) w0])
  · exact norm_actual_ordinary_second_product_uniform_price f g x u v F.reg G.reg
      A B w z a b w0 z0 wz F.val G.val F.du F.dv G.du G.dv F.second G.second

theorem NormActualTwoJetBudget.neg
    {f : E→ℝ} {x u v : E} {A w z : ℝ}
    (F : NormActualTwoJetBudget f x u v A w z) :
    NormActualTwoJetBudget (fun y=>-f y) x u v A w z := by
  have rule (y d : E) : P (fun t=>-f t) d y=-(P f d y) := by
    unfold normActualOrdinaryPartial
    simp only [fderiv_fun_neg,neg_apply]
  have point : P (P (fun t=>-f t) u) v x=P (fun t=>-(P f u t)) v x :=
    congrArg (fun h:E→ℝ=>P h v x) (funext (fun y=>rule y u))
  have line : P (fun t=>-(P f u t)) v x=-(P (P f u) v x) := by
    unfold normActualOrdinaryPartial
    simp only [fderiv_fun_neg,neg_apply]
  refine ⟨F.reg.neg,?_,?_,?_,?_⟩
  · simpa only [abs_neg] using F.val
  · rw [rule,abs_neg];exact F.du
  · rw [rule,abs_neg];exact F.dv
  · rw [point,line,abs_neg];exact F.second

theorem NormActualTwoJetBudget.add
    {f g : E→ℝ} {x u v : E} {A B w z : ℝ}
    (F : NormActualTwoJetBudget f x u v A w z) (G : NormActualTwoJetBudget g x u v B w z) :
    NormActualTwoJetBudget (fun y=>f y+g y) x u v (A+B) w z := by
  have F₀ := F.reg.differentiableAt (by decide)
  have G₀ := G.reg.differentiableAt (by decide)
  have eq : P (fun t=>f t+g t) u=ᶠ[𝓝 x] (fun t=>P f u t+P g u t) := by
    filter_upwards [F.reg.eventually (by decide),G.reg.eventually (by decide)] with y Hy Jy
    exact norm_actual_ordinary_partial_add f g y u (Hy.differentiableAt (by decide))
      (Jy.differentiableAt (by decide))
  have inner : P (P (fun t=>f t+g t) u) v x=P (fun t=>P f u t+P g u t) v x :=
    congrArg (fun L:E→L[ℝ]ℝ=>L v) eq.fderiv_eq
  have outer := norm_actual_ordinary_partial_add (P f u) (P g u) x v
    (norm_actual_ordinary_partial_C1 f x u F.reg) (norm_actual_ordinary_partial_C1 g x u G.reg)
  refine ⟨F.reg.add G.reg,(abs_add_le _ _).trans (add_le_add F.val G.val),?_,?_,?_⟩
  · rw [norm_actual_ordinary_partial_add f g x u F₀ G₀,add_mul]
    exact (abs_add_le _ _).trans (add_le_add F.du G.du)
  · rw [norm_actual_ordinary_partial_add f g x v F₀ G₀,add_mul]
    exact (abs_add_le _ _).trans (add_le_add F.dv G.dv)
  · rw [inner,outer,add_mul]
    exact (abs_add_le _ _).trans (add_le_add F.second G.second)

end
end EMClassification
#print axioms EMClassification.NormActualTwoJetBudget.mul
#print axioms EMClassification.NormActualTwoJetBudget.neg
#print axioms EMClassification.NormActualTwoJetBudget.add

