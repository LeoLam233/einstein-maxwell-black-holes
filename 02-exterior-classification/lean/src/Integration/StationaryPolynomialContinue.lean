import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! C30R L3147–3151. Exact common-polynomial-denominator continuation.
The residual is continued from an actual angle neighbourhood; it is
not assumed at target parameters and does not cross a pole. -/
namespace EMClassification.Tod3.StationaryTransform
open Polynomial Filter Set
open scoped Topology Polynomial
noncomputable section

def OverPolynomial (D : ℝ[X]) (f : ℝ→ℝ) : Prop :=
  ∃ p : ℝ[X],∃ n : ℕ,∀ s, D.eval s≠0 → f s=p.eval s/(D.eval s)^n

theorem polynomial_is_over (D p : ℝ[X]) : OverPolynomial D p.eval := by
  refine ⟨p,0,?_⟩
  intro s _
  simp

theorem polynomialInv_is_over (D : ℝ[X]) : OverPolynomial D (fun s=>(D.eval s)⁻¹) := by
  refine ⟨1,1,?_⟩
  intro s _
  simp only [eval_one,pow_one,one_div]

theorem polynomialOver_add (D : ℝ[X]) {f g : ℝ→ℝ}
    (hf : OverPolynomial D f) (hg : OverPolynomial D g) :
    OverPolynomial D (fun s=>f s+g s) := by
  obtain ⟨p,m,hp⟩ := hf
  obtain ⟨q,n,hq⟩ := hg
  refine ⟨p*D^n+q*D^m,m+n,?_⟩
  intro s h
  change f s+g s = _
  rw [hp s h,hq s h,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,pow_add]
  field_simp

theorem polynomialOver_mul (D : ℝ[X]) {f g : ℝ→ℝ}
    (hf : OverPolynomial D f) (hg : OverPolynomial D g) :
    OverPolynomial D (fun s=>f s*g s) := by
  obtain ⟨p,m,hp⟩ := hf
  obtain ⟨q,n,hq⟩ := hg
  refine ⟨p*q,m+n,?_⟩
  intro s h
  change f s*g s = _
  rw [hp s h,hq s h,eval_mul,pow_add,div_mul_div_comm]

theorem polynomialOver_neg (D : ℝ[X]) {f : ℝ→ℝ}
    (hf : OverPolynomial D f) : OverPolynomial D (fun s=> -f s) := by
  obtain ⟨p,m,hp⟩ := hf
  refine ⟨-p,m,?_⟩
  intro s h
  change -f s = _
  rw [hp s h,eval_neg,neg_div]

theorem polynomialOver_sub (D : ℝ[X]) {f g : ℝ→ℝ}
    (hf : OverPolynomial D f) (hg : OverPolynomial D g) :
    OverPolynomial D (fun s=>f s-g s) := by
  simpa only [sub_eq_add_neg] using polynomialOver_add D hf (polynomialOver_neg D hg)

theorem polynomial_trace_continuation (D : ℝ[X]) (f : ℝ→ℝ)
    (hf : OverPolynomial D f) (a b : ℝ) (ab : a<b)
    (zero : ∀ s ∈ Ioo a b,D.eval s≠0 ∧ f s=0) :
    ∀ s,D.eval s≠0 → f s=0 := by
  obtain ⟨p,n,hp⟩ := hf
  have hz : p=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (Set.Ioo_infinite ab).mono (by
      intro s hs
      obtain ⟨D0,fs⟩ := zero s hs
      rw [hp s D0,div_eq_zero_iff] at fs
      exact fs.resolve_right (pow_ne_zero n D0))
  intro s hs
  simp only [hp s hs,hz,eval_zero,zero_div]

private theorem realPolynomial_eval_continuous (p : ℝ[X]) : Continuous (fun s=>p.eval s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun s : ℝ => (p+q).eval s) = (fun s=>p.eval s)+(fun s=>q.eval s) := by
      funext s; exact Polynomial.eval_add
    rw [h]
    exact hp.add hq
  | monomial n a =>
    have h : (fun s : ℝ => (Polynomial.monomial n a).eval s) =
        (fun _ : ℝ=>a)*(id : ℝ→ℝ)^n := by
      funext s; exact Polynomial.eval_monomial
    rw [h]
    exact (continuous_const : Continuous (fun _ : ℝ=>a)).mul (continuous_id.pow n)

theorem polynomial_angle_continuation (D : ℝ[X]) (f : ℝ→ℝ)
    (D0 : D.eval 1≠0) (hf : OverPolynomial D f)
    (zeroAngle : ∀ᶠ θ in 𝓝 (0:ℝ),f (Real.cos θ)=0) :
    ∀ s,D.eval s≠0 → f s=0 := by
  have hr : Tendsto Real.arccos (𝓝 (1:ℝ)) (𝓝 (0:ℝ)) := by
    have H : Tendsto Real.arccos (𝓝 (1:ℝ)) (𝓝 (Real.arccos 1)) := Real.continuous_arccos.continuousAt
    rwa [Real.arccos_one] at H
  have hz : ∀ᶠ s in 𝓝 (1:ℝ),f (Real.cos (Real.arccos s))=0 := hr.eventually zeroAngle
  have openD : IsOpen {s : ℝ | D.eval s≠0} :=
    isOpen_compl_singleton.preimage (realPolynomial_eval_continuous D)
  have hd : ∀ᶠ s in 𝓝 (1:ℝ),D.eval s≠0 := openD.mem_nhds D0
  obtain ⟨ε,ε0,h⟩ := Metric.eventually_nhds_iff.mp (hd.and hz)
  let δ := min ε 1
  have δ0 : 0<δ := lt_min ε0 zero_lt_one
  apply polynomial_trace_continuation D f hf (1-δ) 1 (sub_lt_self _ δ0)
  intro s hs
  have hdist : dist s 1 < ε := calc
    dist s 1 = 1-s := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hs.2)]; ring
    _ < δ := by linarith [hs.1]
    _ ≤ ε := min_le_left _ _
  obtain ⟨ha,hb⟩ := h hdist
  have lo : -1≤s := by
    have hδ : δ≤1 := min_le_right _ _
    linarith [hs.1]
  rw [Real.cos_arccos lo hs.2.le] at hb
  exact ⟨ha,hb⟩

#print axioms polynomialOver_add
#print axioms polynomialOver_mul
#print axioms polynomial_trace_continuation
#print axioms polynomial_angle_continuation
end
end EMClassification.Tod3.StationaryTransform

