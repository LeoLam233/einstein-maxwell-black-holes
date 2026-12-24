import TOD2_REALIZATION_ACTUAL_CLOCK_NEGATIVE_LINE_LORENTZ_FRAME_R5

/-! A true signed chart need not make its chosen observer the metric
dual of its clock. A negative vector with positive clock and positive
clock kernel already fixes Lorentz signature and the original sign
of the full causal cone in that chart. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem actual_clock_arbitrary_observer_kernel_reduction
    (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) (V:E)
    (_N:B V V<0) (L:0<l V) (S:∀u v,B u v=B v u)
    (_P:∀u,l u=0→u≠0→0<B u u) (u:E) :
    let c:=l u/l V
    let z:=u-c • V
    l z=0 ∧ B z z=B u u-2*c*B u V+c^2*B V V := by
  intro c z
  have CL : c*l V=l u := div_mul_cancel₀ (l u) L.ne'
  constructor
  · simp only [z,map_sub,map_smul,smul_eq_mul,CL,sub_self]
  · simp only [z,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,S V u]
    ring

theorem actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz
    (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) (V:E)
    (N:B V V<0) (L:0<l V) (S:∀u v,B u v=B v u)
    (P:∀u,l u=0→u≠0→0<B u u) :
    (∃ A:E≃L[ℝ]E,∀ u v,B u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ) ∧
    ∀u,u≠0→B u u≤0→(B u V<0↔0<l u) := by
  let κ:=-B V V
  have K:0<κ:=neg_pos.mpr N
  let m:E→L[ℝ]ℝ:=(-κ⁻¹) • B.flip V
  have mv (u:E) : m u= -κ⁻¹ * B u V := rfl
  have M : m V=1 := by
    rw [mv,show B V V= -κ by simp [κ]]
    field_simp [K.ne']
  have MD (u:E) : B u V= -κ*m u := by
    rw [mv]
    field_simp [K.ne']
  have mP (u:E) (m0:m u=0) (u0:u≠0) : 0<B u u := by
    have ⟨Z,Q⟩:=actual_clock_arbitrary_observer_kernel_reduction B l V N L S P u
    let c:=l u/l V
    let z:=u-c • V
    change l z=0 at Z
    change B z z=B u u-2*c*B u V+c^2*B V V at Q
    have bv : B u V=0 := by rw [MD,m0,mul_zero]
    have z0 : z≠0 := by
      intro h
      have U:u=c • V:=sub_eq_zero.mp h
      have W:B u V=c*B V V:=by rw [U,map_smul,smul_apply,smul_eq_mul]
      rw [bv] at W
      have c0:c=0:=(mul_eq_zero.mp W.symm).resolve_right N.ne
      exact u0 (by simpa [c0] using U)
    rw [bv,mul_zero,sub_zero] at Q
    linarith only [P z Z z0,Q,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) N.le]
  refine ⟨actual_clock_dual_negative_line_and_positive_kernel_produce_Lorentz_CLE
    B m V κ K M S MD mP,?_⟩
  have forward (u:E) (_u0:u≠0) (C:B u u≤0) (F:B u V<0) : 0<l u := by
    by_contra! C0
    have ⟨Z,Q⟩:=actual_clock_arbitrary_observer_kernel_reduction B l V N L S P u
    let c:=l u/l V
    let z:=u-c • V
    change l z=0 at Z
    change B z z=B u u-2*c*B u V+c^2*B V V at Q
    have cn:c≤0:=div_nonpos_of_nonpos_of_nonneg C0 L.le
    have z0:z≠0 := by
      intro h
      have U:u=c • V:=sub_eq_zero.mp h
      have W:B u V=c*B V V:=by rw [U,map_smul,smul_apply,smul_eq_mul]
      linarith only [W,F,mul_nonneg_of_nonpos_of_nonpos cn N.le]
    have M₀ : 0≤2*c*B u V :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) cn) F.le
    linarith only [P z Z z0,Q,C,M₀,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) N.le]
  intro u u0 C
  refine ⟨forward u u0 C,?_⟩
  intro T
  rcases lt_trichotomy (B u V) 0 with h|h|h
  · exact h
  · have m0:m u=0:=by rw [mv,h,mul_zero]
    exact False.elim ((not_lt_of_ge C) (mP u m0 u0))
  · have N₀ : -u≠0 := neg_ne_zero.mpr u0
    have C₀ : B (-u) (-u)≤0 := by simpa using C
    have F₀ : B (-u) V<0 := by simpa only [map_neg,neg_apply,neg_lt_zero] using h
    have T₀:=forward (-u) N₀ C₀ F₀
    rw [map_neg] at T₀
    linarith only [T₀,T]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_clock_arbitrary_observer_kernel_reduction
#print axioms EMClassification.ConverseGlue.actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz
