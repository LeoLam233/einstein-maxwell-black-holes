import C30RSeatSpin.OriginalPhysicalTheWholeOppositeAngularDirectionFamilyHasOneCoherentRealRotationAndItsExactQuaternionMonodromyR2
import Mathlib.Algebra.Ring.Periodic

/-! A real angle shift between two genuine unit-angle readings is only
specified modulo 2. The same quaternion lifts fix its choice modulo 4.
Equality along the entire overlap angle line, not independent signs on
three pairs, gives the exact doubled-period triangle law. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Topology PairedGeometry
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

private theorem the_physical_unit_quaternion_is_never_its_own_central_negative
    (q : NativeSpinQuaternion) (h : nativeSpinQNorm q=1) : q≠ -q := by
  intro eq
  have s : actualSpinLiftSign (0:ZMod 2) q=actualSpinLiftSign 1 q := by
    simpa [actualSpinLiftSign] using eq
  exact (show (0:ZMod 2)≠1 by decide) (actual_spin_lift_sign_injective q h s)

theorem the_two_true_angular_quaternion_readers_share_the_whole_line_after_the_unique_physical_phase_choice_modulo_the_double_period
    (A B : C(ℝ,SpinRealMatrix)) (P Q : C(ℝ,NativeSpinQuaternion))
    (SO : ∀ t,(B t).transpose*B t=1 ∧ (B t).det=1)
    (pa : ∀ t,nativeSpinQNorm (P t)=1 ∧ nativeSpinQMatrix (P t)=A t)
    (qb : ∀ t,nativeSpinQNorm (Q t)=1 ∧ nativeSpinQMatrix (Q t)=B t)
    (odd : ∀ t,P (t+2)= -P t)
    (s : ℝ) (shift : ∀t,A (s+t)=B t) :
    let r := if P s=Q 0 then s else s+2
    (r=s ∨ r=s+2) ∧ ∀t,P (r+t)=Q t := by
  classical
  intro r
  have sign0 : nativeSpinQMatrix (P s)=nativeSpinQMatrix (Q 0) := by
    rw [(pa s).2,(qb 0).2]
    simpa only [add_zero] using shift 0
  have r0 : P r=Q 0 := by
    by_cases equal : P s=Q 0
    · exact (congrArg P (if_pos equal)).trans equal
    · have sg := (actual_native_relative_spin_sign_reads (P s) (Q 0) (pa s).1 (qb 0).1 sign0).2
      let d := actualNativeRelativeSpinSign (P s) (Q 0)
      have d0 : d≠0 := by
        intro h
        apply equal
        change actualSpinLiftSign d (Q 0)=P s at sg
        rw [h] at sg
        simpa [actualSpinLiftSign] using sg.symm
      have opposite : P s= -(Q 0) := by
        change actualSpinLiftSign d (Q 0)=P s at sg
        simpa [actualSpinLiftSign,d0] using sg.symm
      change P (if P s=Q 0 then s else s+2)=Q 0
      rw [if_neg equal,odd,opposite,neg_neg]
  have a₂ (t : ℝ) : A (t+2)=A t := by
    rw [←(pa (t+2)).2,←(pa t).2,odd]
    exact (actual_spin_lift_sign_preserves_physical_matrix (1:ZMod 2) (P t)).2
  have choice : r=s ∨ r=s+2 := by
    by_cases equal : P s=Q 0
    · exact Or.inl (if_pos equal)
    · exact Or.inr (if_neg equal)
  have mr (t : ℝ) : A (r+t)=B t := by
    rcases choice with h|h
    · rw [h,shift]
    · rw [h,show s+2+t=s+t+2 by ring,a₂,shift]
  let U : C(ℝ,NativeSpinQuaternion) := ⟨fun t=>P (r+t),P.continuous.comp (continuous_const.add continuous_id)⟩
  obtain ⟨F,_,unique⟩ :=
    actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion B SO 0 (Q 0) (qb 0).1 (qb 0).2
  have u : U=F := unique _ ⟨fun t=>⟨(pa _).1,(pa _).2.trans (mr t)⟩,by change P (r+0)=Q 0; rw [add_zero,r0]⟩
  have q : Q=F := unique _ ⟨qb,rfl⟩
  exact ⟨choice,fun t=>congrArg (fun G : C(ℝ,NativeSpinQuaternion)=>G t) (u.trans q.symm)⟩

theorem the_same_physical_quaternion_return_distinguishes_even_from_odd_integral_angular_turns
    (Q : ℝ→NativeSpinQuaternion) (unit : ∀t,nativeSpinQNorm (Q t)=1)
    (odd : ∀t,Q (t+2)= -Q t)
    (s t : ℝ) (n : ℤ) (read : s=t+2*(n:ℝ)) (coincide : Q s=Q t) :
    ∃ k : ℤ,s=t+4*(k:ℝ) := by
  have period : Function.Periodic Q 4 := by
    intro x
    rw [show x+4=x+2+2 by ring,odd,odd,neg_neg]
  let k := n/2
  have p : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
  have same : Q (t+4*(k:ℝ))=Q t := by
    rw [mul_comm (4:ℝ)]
    exact (period.int_mul k) t
  rcases p with even|neven
  · refine ⟨k,?_⟩
    rw [read,even]
    push_cast
    ring
  · have expr : s=t+4*(k:ℝ)+2 := by
      rw [read,neven]
      push_cast
      ring
    rw [expr,odd,same] at coincide
    exact (the_physical_unit_quaternion_is_never_its_own_central_negative (Q t) (unit t) coincide.symm).elim

theorem the_same_three_actual_extended_quaternion_gauges_take_the_true_angular_cocycle_to_the_spin_double_period
    {J : Type*} (A : J→C(ℝ,SpinRealMatrix)) (Q : J→C(ℝ,NativeSpinQuaternion))
    (SO : ∀j t,(A j t).transpose*(A j t)=1 ∧ (A j t).det=1)
    (read : ∀j t,nativeSpinQNorm (Q j t)=1 ∧ nativeSpinQMatrix (Q j t)=A j t)
    (odd : ∀ j t,Q j (t+2)= -Q j t)
    (s : J→J→ℝ) (shift : ∀ i j t,A i (s i j+t)=A j t)
    (cocycle : ∀ i j k,∃ n : ℤ,s i j+s j k=s i k+2*(n:ℝ)) :
    ∃ r : J→J→ℝ,
      (∀i j,r i j=s i j ∨ r i j=s i j+2) ∧
      (∀i j t,Q i (r i j+t)=Q j t) ∧
      ∀i j k,∃ m : ℤ,r i j+r j k=r i k+4*(m:ℝ) := by
  classical
  let r (i j : J) := if Q i (s i j)=Q j 0 then s i j else s i j+2
  have whole (i j : J) :=
    the_two_true_angular_quaternion_readers_share_the_whole_line_after_the_unique_physical_phase_choice_modulo_the_double_period
      (A i) (A j) (Q i) (Q j) (SO j) (read i) (read j) (odd i) (s i j) (shift i j)
  have step (i j : J) : ∃ n : ℤ,r i j=s i j+2*(n:ℝ) := by
    rcases (whole i j).1 with h|h
    · exact ⟨0,by simpa only [Int.cast_zero,mul_zero,add_zero] using h⟩
    · exact ⟨1,by simpa only [Int.cast_one,mul_one] using h⟩
  refine ⟨r,fun i j=>(whole i j).1,fun i j=>(whole i j).2,?_⟩
  intro i j k
  obtain ⟨a,ha⟩ := step i j
  obtain ⟨b,hb⟩ := step j k
  obtain ⟨c,hc⟩ := step i k
  obtain ⟨m,hm⟩ := cocycle i j k
  have diff : r i j+r j k=r i k+2*((m+a+b-c:ℤ):ℝ) := by
    rw [ha,hb,hc]
    push_cast
    linarith only [hm]
  have matchQ : Q i (r i j+r j k)=Q i (r i k) := by
    have q := (whole j k).2 0
    have a := (whole i j).2 (r j k)
    have b := (whole i k).2 0
    rw [add_zero] at q b
    exact a.trans (q.trans b.symm)
  exact the_same_physical_quaternion_return_distinguishes_even_from_odd_integral_angular_turns
    (Q i) (fun t=>(read i t).1) (odd i) _ _ _ diff matchQ

#print axioms the_two_true_angular_quaternion_readers_share_the_whole_line_after_the_unique_physical_phase_choice_modulo_the_double_period
#print axioms the_same_three_actual_extended_quaternion_gauges_take_the_true_angular_cocycle_to_the_spin_double_period
end
end EMClassification.Tod3.SpinClifford
