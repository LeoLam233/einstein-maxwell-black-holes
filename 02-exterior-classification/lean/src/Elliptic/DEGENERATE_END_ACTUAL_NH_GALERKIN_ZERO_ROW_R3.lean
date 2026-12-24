import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! The finite near-horizon stationary-density approximation uses
the real constant test as a zero row. Thus each Galerkin solve
has a nonzero normalized homogeneous vector, without a uniform
inverse on the positive subspace. -/
namespace EMClassification.Tod4
open Set Filter Function
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualNH_Galerkin_nontrivial_unit_kernel_from_real_constant_test
    (L : E→ₗ[ℝ]E) (obs : E→ₗ[ℝ]ℝ) (r : E) (hn : obs r≠0)
    (ann : ∀ v,obs (L v)=0) :
    ∃ v : E,‖v‖=1 ∧ L v=0 := by
  have no_inj : ¬ Injective L := by
    intro h
    have surj : Surjective L := LinearMap.surjective_of_injective h
    obtain ⟨v,H⟩ := surj r
    exact hn (H ▸ ann v)
  have K : ∃ v : E,v≠0∧L v=0 := by
    by_contra!
    apply no_inj
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v V
    by_contra K
    exact (this v K) (LinearMap.mem_ker.mp V)
  obtain ⟨v,V,Z⟩ := K
  let u := ‖v‖⁻¹ • v
  have P : 0<‖v‖ := norm_pos_iff.mpr V
  refine ⟨u,?_,?_⟩
  · rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P),
      inv_mul_cancel₀ P.ne']
  · rw [show u=‖v‖⁻¹ • v from rfl,map_smul,Z,smul_zero]

theorem actualNH_Galerkin_energy_bound_of_same_normalized_solution
    (D C : ℝ) (_D₀ : 0≤D) (C₀ : 0≤C) (test : D^2≤C*D) : D≤C := by
  by_contra! H
  have D₁ : 0<D := C₀.trans_lt H
  exact (not_lt.mpr test) (by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right H D₁)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_Galerkin_nontrivial_unit_kernel_from_real_constant_test
#print axioms EMClassification.Tod4.actualNH_Galerkin_energy_bound_of_same_normalized_solution
