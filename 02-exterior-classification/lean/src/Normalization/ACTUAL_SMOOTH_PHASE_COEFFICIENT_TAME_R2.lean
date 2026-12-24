import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform bounds for one smooth coefficient evaluated on
the same small stationary phase. The constant is chosen
on a fixed compact convex neighborhood before any large
radius or transverse height is chosen. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2550000

theorem norm_actual_smooth_phase_coefficient_uniform_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set V) (p₀ : V) (base:p₀∈K) (hk:IsCompact K) (conv:Convex ℝ K)
    (a : V→ℝ) (reg:∀p∈K,ContDiffAt ℝ 1 a p) :
    ∃C>0,
      (∀p∈K,|a p-a p₀|≤C*‖p-p₀‖ ∧ |a p|≤C) ∧
      ∀{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u:E→V) (x v:E),DifferentiableAt ℝ u x→u x∈K→
        |fderiv ℝ (a ∘ u) x v|≤C*‖fderiv ℝ u x v‖ := by
  let M := fun p:V=>|a p|+‖fderiv ℝ a p‖
  have mc : ContinuousOn M K := by
    intro p hp
    exact ((reg p hp).continuousAt.abs.add
      ((reg p hp).fderiv_right (m:=0) (by decide)).continuousAt.norm).continuousWithinAt
  obtain ⟨b,hb⟩ := hk.bddAbove_image mc
  let C := max 1 b
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  have bnd (p:V) (hp:p∈K) : M p≤C := (hb (mem_image_of_mem M hp)).trans (le_max_right _ _)
  have d (p:V) (hp:p∈K) : ‖fderiv ℝ a p‖≤C :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (bnd p hp)
  refine ⟨C,hC,fun p hp=>⟨?_,(le_add_of_nonneg_right (norm_nonneg _)).trans (bnd p hp)⟩,?_⟩
  · rw [←Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(reg x hx).differentiableAt (by decide)) d conv base hp
  · intro E _ _ u x v uC hx
    have aD := ((reg _ hx).differentiableAt (by decide)).hasFDerivAt
    rw [(aD.comp x uC.hasFDerivAt).fderiv,←Real.norm_eq_abs]
    exact ((fderiv ℝ a (u x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (d _ hx) (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_smooth_phase_coefficient_uniform_bounds
