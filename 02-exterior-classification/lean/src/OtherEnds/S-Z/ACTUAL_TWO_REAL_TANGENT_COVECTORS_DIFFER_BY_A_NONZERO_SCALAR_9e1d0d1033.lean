import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

namespace EMClassification
theorem other_end_actual_nonzero_covector_annihilating_a_unit_defining_kernel_is_a_nonzero_scalar_multiple
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F Q:E→L[ℝ]ℝ) (u n:E) (hF:F u=1) (hN:Q n≠0)
    (hK:∀ w:E, F w=0 → Q w=0) :
    Q u≠0 ∧ ∀ w:E, Q w=Q u*F w := by
  have h (w:E) : Q w=Q u*F w := by
    have hf : F (w-F w • u)=0 := by rw [map_sub,map_smul,hF,smul_eq_mul,mul_one,sub_self]
    have he := hK _ hf
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
    exact he.trans (mul_comm _ _)
  refine ⟨?_,h⟩
  intro hu
  apply hN
  rw [h n,hu,zero_mul]
end EMClassification
#print axioms EMClassification.other_end_actual_nonzero_covector_annihilating_a_unit_defining_kernel_is_a_nonzero_scalar_multiple
