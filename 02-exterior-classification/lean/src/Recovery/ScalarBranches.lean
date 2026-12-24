import integration_tod3.SpinParallelActual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! C30R L5161–5175, L5229–5250. The scalar recovery on the actual
normalized horizontal fields. The fixed invariant and several genuine
coordinate identifications are produced from the same two derivative
rows; the global connected/complete level geometry is separate. -/
namespace EMClassification.Tod3.Recovery

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem same_path_mass_invariant {p N E : ℝ→ℝ}
    (dp : ∀ t,HasDerivAt p (N t*E t) t) (dN : ∀ t,HasDerivAt N (p t*E t) t)
    (a b : ℝ) : p b^2-N b^2=p a^2-N a^2 := by
  have d (t : ℝ) : HasDerivAt (fun x => p x^2-N x^2) 0 t := by
    have q := ((dp t).pow 2).sub ((dN t).pow 2)
    convert q using 1
    ring
  have s := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=a) (b:=b) (fun t _=>d t) (intervalIntegrable_const (c:=(0:ℝ)))
  exact sub_eq_zero.mp (by simpa using s.symm)

theorem same_path_harmonic_log {p N E : ℝ→ℝ} {t : ℝ}
    (P : 0<p t+N t) (dp : HasDerivAt p (N t*E t) t) (dN : HasDerivAt N (p t*E t) t) :
    HasDerivAt (fun x=>Real.log (p x+N x)) (E t) t := by
  have d := (dp.add dN).log P.ne'
  convert d using 1
  simp only [Pi.add_apply]
  field_simp [P.ne']
  ring

theorem scalar_norm_split {p N xnorm b β d₀ : ℝ}
    (h : N^2-xnorm=p^2+b^2+β^2-1) (a : p^2-N^2=d₀^2) :
    xnorm+b^2=1-β^2-d₀^2 := by linarith only [h,a]

theorem equal_branch_static {X₂ b p N : ℝ} (x : 0≤X₂) (q : X₂+b^2=0)
    (P : 0<p) (n : 0<N) (on : p^2-N^2=0) :
    X₂=0 ∧ b=0 ∧ p=N := by
  have b0 : b=0 := by nlinarith only [x,q]
  have h2 : (p-N)*(p+N)=0 := by nlinarith only [on]
  have h := (mul_eq_zero.mp h2).resolve_right (add_pos P n).ne'
  exact ⟨by nlinarith only [q,b0],b0,sub_eq_zero.mp h⟩

theorem positive_gap {p N d₀ : ℝ} (hp : 0<p) (_hn : 0≤N) (h : 0<d₀) (inv : p^2-N^2=d₀^2) :
    N<p := by
  have sq : N^2<p^2 := by nlinarith only [sq_pos_of_pos h,inv]
  by_contra! u
  exact (not_le_of_gt sq) (pow_le_pow_left₀ hp.le u 2)

theorem exact_round_cylinder_parameters {p N d₀ : ℝ}
    (p0 : 0<p) (N0 : 0<N) (δ : 0<d₀) (inv : p^2-N^2=d₀^2) :
    let lev := Real.log (p+N)-Real.log d₀
    p=d₀*Real.cosh lev ∧ N=d₀*Real.sinh lev := by
  dsimp only
  let lev := Real.log (p+N)-Real.log d₀
  have plus : Real.exp lev=(p+N)/d₀ := by
    unfold lev
    rw [Real.exp_sub,Real.exp_log (add_pos p0 N0),Real.exp_log δ]
  have minus : Real.exp (-lev)=(p-N)/d₀ := by
    rw [Real.exp_neg,plus]
    field_simp [(add_pos p0 N0).ne',δ.ne']
    nlinarith only [inv]
  rw [Real.cosh_eq,Real.sinh_eq]
  change p=d₀*((Real.exp lev+Real.exp (-lev))/2) ∧ N=d₀*((Real.exp lev-Real.exp (-lev))/2)
  rw [plus,minus]
  constructor <;> (field_simp [δ.ne']; ring)

theorem exact_degenerate_cylinder_parameters {p N : ℝ}
    (p0 : 0<p) (n0 : 0<N) (inv : p^2-N^2=0) :
    let lev := Real.log (p+N)-Real.log 2
    p=Real.exp lev ∧ N=Real.exp lev := by
  have h := (equal_branch_static (X₂:=0) (b:=0) (by norm_num) (by norm_num) p0 n0 inv).2.2
  dsimp only
  rw [Real.exp_sub,Real.exp_log (add_pos p0 n0),Real.exp_log (by norm_num : (0:ℝ)<2),h]
  constructor <;> ring

#print axioms same_path_mass_invariant
#print axioms same_path_harmonic_log
#print axioms positive_gap
#print axioms exact_round_cylinder_parameters
#print axioms exact_degenerate_cylinder_parameters

end
end EMClassification.Tod3.Recovery
