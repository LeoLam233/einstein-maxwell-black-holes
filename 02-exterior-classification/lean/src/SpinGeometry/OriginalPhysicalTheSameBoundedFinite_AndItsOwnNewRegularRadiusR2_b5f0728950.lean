import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal regular positive chart of the same physical graph is
cofinal with the old true end. The regular normal X¹ is one and the
same raw radius multiplied by cosh of the true finite meridian height.
At no point is the old angle compared with the present corotating
angle at zero radius. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_actual_bounded_finite_meridian_keeps_one_earlier_whole_raw_closed_tail_inside_its_own_open_regular_collar
    {Q C : Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (e k : OpenPartialHomeomorph Q (ℝ×C)) (b c B : ℝ) (c0 : 0<c)
    (τ : Q→ℝ)
    (range : ∀q∈e.source,b<(e q).1 → |τ q|≤B) :
    let r (q : Q) := Real.exp (-(e q).1)
    let x (q : Q) := r q*Real.cosh (τ q)
    let raw (s : ℝ) := {q : Q | q∈e.source ∧ r q≤s}
    (∀q,q∈k.source ↔ q∈e.source ∧ b<(e q).1 ∧ 0<x q ∧ x q<c) →
    (∀q∈k.source,(k q).1=x q) →
    (Monotone raw) ∧
    (∀q∈k.source,q∈raw (k q).1) ∧
    ∃d : ℝ,0<d ∧ d<Real.exp (-b) ∧ raw d⊆k.source := by
  intro r x raw src charts
  have rpos (q : Q) : 0<r q := Real.exp_pos _
  have small (q : Q) : r q≤x q := by
    change r q≤r q*Real.cosh (τ q)
    let A := Real.exp (τ q)
    let B := Real.exp (-(τ q))
    have AB : A*B=1 := by
      change Real.exp (τ q)*Real.exp (-(τ q))=1
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    have E : (A-1)^2*B=A+B-2 := by
      calc
        _=A*(A*B)+B-2*(A*B) := by ring
        _=_ := by rw [AB,mul_one,mul_one]
    have N : 0≤A+B-2 := E ▸ mul_nonneg (sq_nonneg (A-1)) (Real.exp_pos _).le
    have c1 : 1≤Real.cosh (τ q) := by
      rw [Real.cosh_eq]
      change 1≤(A+B)/2
      linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left c1 (rpos q).le
  have bnd (q : Q) (qe : q∈e.source) (qb : b<(e q).1) : x q≤r q*Real.exp B := by
    obtain ⟨L,R⟩ := abs_le.mp (range q qe qb)
    have ea := Real.exp_le_exp.mpr R
    have eb := Real.exp_le_exp.mpr (show -(τ q)≤B from by linarith)
    have H : Real.cosh (τ q)≤Real.exp B := by
      rw [Real.cosh_eq]
      linarith
    exact mul_le_mul_of_nonneg_left H (rpos q).le
  have ep : 0<Real.exp (-b) := Real.exp_pos _
  have eB : 0<Real.exp B := Real.exp_pos _
  let d := min (Real.exp (-b)/2) ((c/2)/(Real.exp B))
  have dp : 0<d := lt_min (half_pos ep) (div_pos (half_pos c0) eB)
  have de : d<Real.exp (-b) := (min_le_left _ _).trans_lt (half_lt_self ep)
  refine ⟨?_,?_,d,dp,de,?_⟩
  · intro p q pq z hz
    exact ⟨hz.1,hz.2.trans pq⟩
  · intro q hq
    refine ⟨((src q).mp hq).1,?_⟩
    rw [charts q hq]
    exact small q
  · intro q hq
    have qe := hq.1
    have qb : b<(e q).1 := by
      have S : Real.exp (-(e q).1)<Real.exp (-b) := hq.2.trans_lt de
      have ss := Real.exp_lt_exp.mp S
      linarith
    have xr : x q<c := calc
      x q ≤ r q*Real.exp B := bnd q qe qb
      _ ≤ d*Real.exp B := mul_le_mul_of_nonneg_right hq.2 eB.le
      _ ≤ ((c/2)/(Real.exp B))*Real.exp B :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) eB.le
      _ = c/2 := div_mul_cancel₀ _ eB.ne'
      _ < c := half_lt_self c0
    exact (src q).mpr ⟨qe,qb,(rpos q).trans_le (small q),xr⟩

#print axioms the_actual_bounded_finite_meridian_keeps_one_earlier_whole_raw_closed_tail_inside_its_own_open_regular_collar
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
