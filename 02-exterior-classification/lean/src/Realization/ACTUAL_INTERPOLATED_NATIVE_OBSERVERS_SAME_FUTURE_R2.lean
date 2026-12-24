import TOD2_REALIZATION_ACTUAL_CLOCK_WITH_NONDUAL_TIMELIKE_OBSERVER_R2
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3

/-! A convex interpolation between the two actual physical future
observers on an overlap preserves the entire original future cone.
It need not make either one be the dual of a clock. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel

theorem actual_same_lorentz_form_positive_clock_from_negative_native_observer
    (B:E→L[ℝ]E→L[ℝ]ℝ) (A:E≃L[ℝ]E)
    (R:∀u v,B u v= -(A u 0*A v 0)+∑j:Ix3,A u j.succ*A v j.succ)
    (u:E) (N:B u u<0) :
    ∃ l:E→L[ℝ]ℝ,0<l u ∧ ∀w,l w=0→w≠0→0<B w w := by
  have s (v:E) : 0≤∑j:Ix3,A v j.succ*A v j.succ:=
    Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
  have h : A u 0≠0 := by
    intro H
    have E₀:=R u u
    rw [H,zero_mul,neg_zero,zero_add] at E₀
    exact (not_lt_of_ge (E₀.symm ▸ s u)) N
  let l:=A u 0 • ((axisRead 0).comp (A:E→L[ℝ]E))
  have ev (w:E):l w=A u 0*A w 0:=rfl
  refine ⟨l,by rw [ev];exact mul_self_pos.mpr h,fun w W w0=>?_⟩
  have k : A w 0=0 := by
    rw [ev] at W
    exact (mul_eq_zero.mp W).resolve_left h
  rw [R,k,zero_mul,neg_zero,zero_add]
  by_contra! H
  have sum0 : (∑j:Ix3,A w j.succ*A w j.succ)=0:=le_antisymm H (s w)
  have every (j:Ix3) : A w j.succ=0 := by
    have J : A w j.succ*A w j.succ≤∑l:Ix3,A w l.succ*A w l.succ:=
      Finset.single_le_sum (f:=fun l:Ix3=>A w l.succ*A w l.succ) (fun _ _=>mul_self_nonneg _) (Finset.mem_univ j)
    rw [sum0] at J
    exact (mul_self_eq_zero.mp (le_antisymm J (mul_self_nonneg _)))
  have Aw : A w=0 := by
    apply PiLp.ext
    intro d
    exact Fin.cases k every d
  exact w0 (A.injective (Aw.trans (map_zero A).symm))

theorem actual_lorentz_same_future_observers_can_be_interpolated
    (B:E→L[ℝ]E→L[ℝ]ℝ) (A:E≃L[ℝ]E)
    (R:∀u v,B u v= -(A u 0*A v 0)+∑j:Ix3,A u j.succ*A v j.succ)
    (u v:E) (U:B u u<0) (V:B v v<0) (S:B v u<0)
    (θ:ℝ) (a:0≤θ) (b:θ≤1) :
    let w:=(1-θ) • u+θ • v
    B w w<0 ∧ (∀z:E,z≠0→B z z≤0→(B z w<0↔B z u<0)) := by
  intro w
  obtain ⟨l,Lu,LP⟩:=actual_same_lorentz_form_positive_clock_from_negative_native_observer B A R u U
  have s (x y:E) : B x y=B y x := by
    rw [R,R]
    simp only [mul_comm]
  have K := (actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz B l u U Lu s LP).2
  have v0:v≠0 := by
    intro h
    simp [h] at V
  have Lv : 0<l v := (K v v0 V.le).mp S
  have At : 0≤1-θ:=sub_nonneg.mpr b
  have Wv : B w w=(1-θ)^2*B u u+2*(1-θ)*θ*B v u+θ^2*B v v := by
    simp only [w,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,s u v]
    ring
  have N : B w w<0 := by
    rw [Wv]
    by_cases h : θ=0
    · simpa [h] using U
    have hn : 0<θ:=lt_of_le_of_ne a (Ne.symm h)
    have C : 0≤2*(1-θ)*θ:=by positivity
    apply add_neg_of_nonpos_of_neg
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) U.le)
        (mul_nonpos_of_nonneg_of_nonpos C S.le)
    · exact mul_neg_of_pos_of_neg (sq_pos_of_pos hn) V
  have Lw : 0<l w := by
    simp only [w,map_add,map_smul,smul_eq_mul]
    by_cases h:θ=0
    · simpa [h] using Lu
    exact add_pos_of_nonneg_of_pos (mul_nonneg At Lu.le) (mul_pos (lt_of_le_of_ne a (Ne.symm h)) Lv)
  have J := (actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz B l w N Lw s LP).2
  exact ⟨N,fun z z0 C=>(J z z0 C).trans (K z z0 C).symm⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_same_lorentz_form_positive_clock_from_negative_native_observer
#print axioms EMClassification.ConverseGlue.actual_lorentz_same_future_observers_can_be_interpolated
