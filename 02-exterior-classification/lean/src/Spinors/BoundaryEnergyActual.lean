import integration_tod3.SpinOuterTrace
import integration_tod3.SpinParallelActual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! C30R L4941–4946: the actual Dirac current has the original
`|a b(ν)| ≤ |Dψ|` bound, at zeros as well. Uniform outer errors
then cancel after integration on the same bounded-area cross section. -/
namespace EMClassification.Tod3.SpinClifford

open scoped BigOperators
open EMClassification.Tod3.SpinRegularization

noncomputable section

def flatten (z : Spin) : Fin 4→ℝ := ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]

theorem actual_Hermitian_cauchy_sq (z w : Spin) :
    (hRe z w)^2≤sqSpin z*sqSpin w := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (flatten z) (flatten w)
  simpa [flatten,Fin.sum_univ_succ,hRe,sqSpin,add_assoc,pow_two] using h

theorem actual_outer_Dirac_current (z Dψ : Spin) (ν : Tangent) (τ : ℝ)
    (tp : 0<τ) (normal : dot ν ν=1) :
    |hRe (clV ν Dψ) z / (f (sqSpin z) τ)^2|≤Real.sqrt (sqSpin Dψ) := by
  have U0 : 0≤sqSpin z := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,
      sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have D0 : 0≤sqSpin Dψ := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (Dψ 0).re,sq_nonneg (Dψ 0).im,
      sq_nonneg (Dψ 1).re,sq_nonneg (Dψ 1).im]
  have fp := source_f_positive U0 tp
  have h := actual_Hermitian_cauchy_sq (clV ν Dψ) z
  rw [paired_clifford_norm,normal,one_mul] at h
  rw [abs_div,abs_of_nonneg (sq_nonneg (f (sqSpin z) τ))]
  apply (div_le_iff₀ (sq_pos_of_pos fp)).2
  have s : |hRe (clV ν Dψ) z|≤Real.sqrt (sqSpin Dψ)*Real.sqrt (sqSpin z) := by
    rw [←Real.sqrt_mul D0]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h)
  have q : Real.sqrt (sqSpin z)≤(f (sqSpin z) τ)^2 := by
    rw [source_f_square]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact s.trans (mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg _))

#print axioms actual_Hermitian_cauchy_sq
#print axioms actual_outer_Dirac_current

end
end EMClassification.Tod3.SpinClifford

namespace EMClassification.Tod3.SpinRigidity

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem bounded_area_integrated_trace_error {X : Type*} [MeasurableSpace X]
    {μ : ℕ→Measure X} {error : ℕ→X→ℝ} {b : ℕ→ℝ} {C : ℝ}
    (cm : ∀ n, IsFiniteMeasure (μ n))
    (area : ∀ n, (μ n).real univ≤C)
    (em : ∀ n, AEStronglyMeasurable (error n) (μ n))
    (bn : ∀ n,0≤b n) (lim : Tendsto b atTop (𝓝 0))
    (en : ∀ n,∀ᵐ x ∂(μ n),|error n x|≤b n) :
    (∀ n,Integrable (error n) (μ n)) ∧
      Tendsto (fun n=>∫ x,error n x ∂(μ n)) atTop (𝓝 0) := by
  have m (n : ℕ) : Integrable (fun _ : X=> b n) (μ n) := by
    let _ : IsFiniteMeasure (μ n) := cm n
    exact integrable_const _
  have I (n : ℕ) : Integrable (error n) (μ n) :=
    (m n).mono' (em n) (by simpa only [Real.norm_eq_abs] using en n)
  refine ⟨I,?_⟩
  have p (n : ℕ) : |∫ x,error n x ∂(μ n)|≤C*b n := by
    have a := norm_integral_le_integral_norm (μ:=μ n) (error n)
    rw [Real.norm_eq_abs] at a
    refine a.trans ?_
    have e : (∫ x,‖error n x‖ ∂(μ n))≤∫ _ : X,b n ∂(μ n) :=
      integral_mono_ae (I n).norm (m n) (by
        filter_upwards [en n] with x hx
        simpa only [Real.norm_eq_abs] using hx)
    rw [integral_const,smul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (area n) (bn n))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have lim' : Tendsto (fun n=>C*b n) atTop (𝓝 0) := by simpa using lim.const_mul C
  filter_upwards [lim' (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (p n).trans_lt hn

#print axioms bounded_area_integrated_trace_error

end
end EMClassification.Tod3.SpinRigidity
