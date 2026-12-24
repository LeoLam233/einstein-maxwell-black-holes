import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open scoped ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ×ℝ)
local notation "B" => (E→L[ℝ]E→L[ℝ]ℝ)
local notation "u₀" => (((1:ℝ),(0:ℝ)) : E)
local notation "u₁" => (((0:ℝ),(1:ℝ)) : E)

/-- The four actual two-dimensional metric slots give exactly the
whole native continuous bilinear form. This uses the fixed written
coordinate basis, not an independently chosen orthonormal frame. -/
theorem c30rTod5_the_four_literal_angular_metric_slots_recover_the_entire_native_bilinear_form (g:B) :
    let a:E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
    let b:E→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
    g=(g u₀ u₀) • a.smulRight a+(g u₀ u₁) • a.smulRight b+
      (g u₁ u₀) • b.smulRight a+(g u₁ u₁) • b.smulRight b :=by
  intro a b
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have uu:(u.1 • u₀+u.2 • u₁:E)=u:=by
    obtain ⟨x,y⟩:=u
    apply Prod.ext <;> simp
  have vv:(v.1 • u₀+v.2 • u₁:E)=v:=by
    obtain ⟨x,y⟩:=v
    apply Prod.ext <;> simp
  have G:g u v=g (u.1 • u₀+u.2 • u₁) (v.1 • u₀+v.2 • u₁):=by rw [uu,vv]
  rw [G]
  simp only [a,b,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  change v.1*(u.1*g u₀ u₀+u.2*g u₁ u₀) + v.2*(u.1*g u₀ u₁+u.2*g u₁ u₁) =
    g u₀ u₀*(u.1*v.1)+g u₀ u₁*(u.1*v.2)+g u₁ u₀*(u.2*v.1)+g u₁ u₁*(u.2*v.2)
  ring

private theorem c30rTod5_scalar_smoothness_times_one_fixed_normed_tensor
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    {W:Type}[NormedAddCommGroup W][NormedSpace ℝ W]
    {a:X→ℝ}{O:Set X}(h:ContDiffOn ℝ ∞ a O)(v:W):
    ContDiffOn ℝ ∞ (fun x=>a x • v) O:=h.smul contDiffOn_const

theorem c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (g:X→B)(O:Set X)
    (a:ContDiffOn ℝ ∞ (fun x=>g x u₀ u₀) O)
    (b:ContDiffOn ℝ ∞ (fun x=>g x u₀ u₁) O)
    (c:ContDiffOn ℝ ∞ (fun x=>g x u₁ u₀) O)
    (d:ContDiffOn ℝ ∞ (fun x=>g x u₁ u₁) O):
    ContDiffOn ℝ ∞ g O:=by
  letI : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedSpace ℝ B := ContinuousLinearMap.toNormedSpace
  let p:E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let q:E→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have sa:ContDiffOn ℝ ∞ (fun x=>(g x u₀ u₀) • p.smulRight p : X→B) O:=c30rTod5_scalar_smoothness_times_one_fixed_normed_tensor a (p.smulRight p)
  have sb:ContDiffOn ℝ ∞ (fun x=>(g x u₀ u₁) • p.smulRight q : X→B) O:=c30rTod5_scalar_smoothness_times_one_fixed_normed_tensor b (p.smulRight q)
  have sc:ContDiffOn ℝ ∞ (fun x=>(g x u₁ u₀) • q.smulRight p : X→B) O:=c30rTod5_scalar_smoothness_times_one_fixed_normed_tensor c (q.smulRight p)
  have sd:ContDiffOn ℝ ∞ (fun x=>(g x u₁ u₁) • q.smulRight q : X→B) O:=c30rTod5_scalar_smoothness_times_one_fixed_normed_tensor d (q.smulRight q)
  exact (((sa.add sb).add sc).add sd).congr
    (fun x _=>c30rTod5_the_four_literal_angular_metric_slots_recover_the_entire_native_bilinear_form (g x))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_four_literal_angular_metric_slots_recover_the_entire_native_bilinear_form
#print axioms EMClassification.Tod4.c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form
