import integration_tod3.SpinParallelActual
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! C30R L5005–13. Derive the scalar norm equation from the same
physical spin components and the same skew metric connection.
The three coefficients are the 01, 02, 12 entries of the actual
orthonormal connection one-form, evaluated on the chosen direction. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def writtenSpinConnection (a : Tangent) (q : Spin) : Spin :=
  ((a 0/2:ℝ):ℂ) • cl 0 (cl 1 q)+
  ((a 1/2:ℝ):ℂ) • cl 0 (cl 2 q)+
  ((a 2/2:ℝ):ℂ) • cl 1 (cl 2 q)

theorem actual_written_spin_connection_skew (a : Tangent) (q r : Spin) :
    hRe (writtenSpinConnection a q) r = -hRe q (writtenSpinConnection a r) := by
  unfold writtenSpinConnection
  spin_components

theorem actual_written_parallel_norm_rate (E V a : Tangent) (q dq : Spin)
    (h : dq= -writtenSpinConnection a q-(1/2:ℂ) • clV E (clV V q)) :
    2*hRe dq q=dot E V*sqSpin q := by
  rw [h,writtenSpinConnection]
  simp only [hRe,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  spin_components

theorem actual_sqSpin_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E→Spin) (x : E) (Z : Fin 2→E→L[ℝ] ℂ)
    (H : ∀ i,HasFDerivAt (fun y=>q y i) (Z i) x) :
    DifferentiableAt ℝ (fun y=>sqSpin (q y)) x ∧
      ∀ v : E,(fderiv ℝ (fun y=>sqSpin (q y)) x) v=2*hRe (fun i=>Z i v) (q x) := by
  have R (i : Fin 2) := Complex.reCLM.hasFDerivAt.comp x (H i)
  have I (i : Fin 2) := Complex.imCLM.hasFDerivAt.comp x (H i)
  have G := ((R 0).mul (R 0)).add ((I 0).mul (I 0)) |>.add
    (((R 1).mul (R 1)).add ((I 1).mul (I 1)))
  change HasFDerivAt (fun y=>sqSpin (q y)) _ x at G
  refine ⟨G.differentiableAt,fun v=>?_⟩
  rw [G.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    smul_apply,Complex.reCLM_apply,Complex.imCLM_apply,Function.comp_apply,hRe]
  ring

theorem actual_written_parallel_scalar_from_spin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E→Spin) (x : E) (Z : Fin 2→E→L[ℝ] ℂ)
    (H : ∀ i,HasFDerivAt (fun y=>q y i) (Z i) x)
    (E₀ : Tangent) (V a : E→Tangent)
    (par : ∀ v,(fun i=>Z i v)=
      -writtenSpinConnection (a v) (q x)-(1/2:ℂ) • clV E₀ (clV (V v) (q x))) :
    DifferentiableAt ℝ (fun y=>sqSpin (q y)) x ∧
      ∀ v : E,(fderiv ℝ (fun y=>sqSpin (q y)) x) v=dot E₀ (V v)*sqSpin (q x) := by
  obtain ⟨qd,Q⟩ := actual_sqSpin_fderiv q x Z H
  exact ⟨qd,fun v=>(Q v).trans (actual_written_parallel_norm_rate E₀ (V v) (a v)
    (q x) (fun i=>Z i v) (par v))⟩

#print axioms actual_written_spin_connection_skew
#print axioms actual_written_parallel_norm_rate
#print axioms actual_sqSpin_fderiv
#print axioms actual_written_parallel_scalar_from_spin
end
end EMClassification.Tod3.SpinClifford
