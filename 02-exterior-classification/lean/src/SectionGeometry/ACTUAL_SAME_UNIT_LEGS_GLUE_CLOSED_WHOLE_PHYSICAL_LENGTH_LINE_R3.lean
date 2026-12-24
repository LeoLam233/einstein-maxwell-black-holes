import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import CHRONOLOGY_LOCAL_ENDPOINT_ARITHMETIC_R2

open Set Function
namespace EMClassification.Tod4

/-- Native finite legs with literal physical endpoint agreement form
one curve on the original common length line. No derivative agreement
at the junctions is required, and each old closed leg is preserved
literally, including both endpoint events. -/
theorem actualS1_same_finite_physical_legs_glue_closed_unit_length_intervals
    {M : Type*} (t : ℕ→ℝ) (T : Monotone t) (p : ℕ→ℝ→M) (n : ℕ)
    (join : ∀ j,j+1<n→p j (t (j+1))=p (j+1) (t (j+1))) :
    ∃ γ : ℝ→M,∀ j<n,EqOn γ (p j) (Icc (t j) (t (j+1))) := by
  classical
  induction n with
  | zero => exact ⟨p 0,fun j J=>False.elim (Nat.not_lt_zero _ J)⟩
  | succ n ih =>
    by_cases n0 : n=0
    · subst n
      exact ⟨p 0,fun j J=>by have E : j=0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp J); rw [E]; exact fun _ _=>rfl⟩
    have nP : 0<n := Nat.pos_of_ne_zero n0
    obtain ⟨γ,H⟩ := ih (fun j J=>join j (J.trans n.lt_succ_self))
    let h : ℝ→M := fun s=>if s≤t n then γ s else p n s
    have same : γ (t n)=p n (t n) := by
      have Q : n-1+1=n := Nat.sub_add_cancel nP
      have I : t n∈Icc (t (n-1)) (t (n-1+1)) := ⟨T (Nat.sub_le _ _),by rw [Q]⟩
      have H₁ := H (n-1) (Nat.sub_lt nP zero_lt_one) I
      have J₁ := join (n-1) (by rw [Q]; exact n.lt_succ_self)
      rw [Q] at J₁
      exact H₁.trans J₁
    refine ⟨h,fun j J s S=>?_⟩
    rcases (Nat.lt_succ_iff.mp J).lt_or_eq with L|E
    · have G := S.2.trans (T (Nat.succ_le_of_lt L))
      exact (ite_eq_left G).trans (H j L S)
    · subst j
      have K : t n≤s := S.1
      rcases K.lt_or_eq with A|B
      · exact ite_eq_right (not_le.mpr A)
      · rw [←B]
        exact (ite_eq_left le_rfl).trans same

/-- Moving a native unit-speed finite leg onto its actual global
prefix time does not alter its ordinary tangent, including when
the original derivative is only known at the selected time. -/
theorem actualS1_same_finite_leg_ordinary_velocity_under_prefix_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ→E) (v : E) (a t : ℝ)
    (D : HasDerivAt x v (t-a)) :
    HasDerivAt (fun s=>x (s-a)) v t := by
  have e : HasDerivAt (fun s : ℝ=>s-a) 1 t := by
    exact (hasDerivAt_id t).sub_const a
  change HasDerivAt (x ∘ fun s : ℝ=>s-a) v t
  simpa only [one_smul] using D.scomp t e

end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_finite_physical_legs_glue_closed_unit_length_intervals
#print axioms EMClassification.Tod4.actualS1_same_finite_leg_ordinary_velocity_under_prefix_shift
