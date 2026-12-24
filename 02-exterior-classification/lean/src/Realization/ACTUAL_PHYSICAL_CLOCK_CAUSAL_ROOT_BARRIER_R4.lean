import TOD4_GRAPH_ACTUAL_FACE_FLAT_EXTENSION_DERIVATIVE_R3
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Scalar root comparison with a true varying physical clock.
The squared positive part is differentiable even at the contact
point; no positive gap, nonzero crossing speed or differentiable
inverse time parameter is assumed. -/
namespace EMClassification.ConverseCut
open Set Filter Function Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualPositiveSquare (x:ℝ) : ℝ := (max x 0)^2

theorem actual_positive_square_true_derivative (x:ℝ) :
    HasDerivAt actualPositiveSquare (2*max x 0) x := by
  rcases lt_trichotomy x 0 with neg|z|pos
  · have E : actualPositiveSquare=ᶠ[𝓝 x] (fun _ : ℝ=>0) := by
      filter_upwards [Iio_mem_nhds neg] with y Y
      change y<0 at Y
      simp [actualPositiveSquare,max_eq_right Y.le]
    rw [max_eq_right neg.le,mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq E
  · subst x
    have v : ∀ y:ℝ, ‖actualPositiveSquare y‖≤1*‖y-0‖^2 := by
      intro y
      have H : max y 0≤|y| := max_le (le_abs_self _) (abs_nonneg _)
      unfold actualPositiveSquare
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sub_zero,Real.norm_eq_abs,one_mul]
      exact pow_le_pow_left₀ (le_max_right _ _) H 2
    have d := actualGraph_quadratic_flat_has_zero_fderiv actualPositiveSquare (0:ℝ) 1
      zero_le_one (by simp [actualPositiveSquare]) (Eventually.of_forall v)
    simpa only [max_self,mul_zero,zero_apply] using d.hasDerivAt
  · have E : actualPositiveSquare=ᶠ[𝓝 x] (fun y:ℝ=>y^2) := by
      filter_upwards [Ioi_mem_nhds pos] with y Y
      change 0<y at Y
      simp [actualPositiveSquare,max_eq_left Y.le]
    rw [max_eq_left pos.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq E

theorem actual_root_forward_nonpositive_from_physical_clock
    (y τ dy dτ:ℝ→ℝ) (a b K:ℝ) (AB:a≤b)
    (Y:ContinuousOn y (Icc a b)) (Q:ContinuousOn τ (Icc a b))
    (DY:∀x∈Ioo a b,HasDerivAt y (dy x) x)
    (DT:∀x∈Ioo a b,HasDerivAt τ (dτ x) x)
    (H:∀x∈Ioo a b,dy x≤K * |y x| * dτ x)
    (Ya:y a≤0) : y b≤0 := by
  let P:=actualPositiveSquare
  let W:=fun s=>Real.exp ((-2*K)*τ s)*P (y s)
  have PC : Continuous P := (continuous_id.max continuous_const).pow 2
  have WC : ContinuousOn W (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c:=-2*K)).mul Q)).mul
      (PC.comp_continuousOn Y)
  have D (t:ℝ) (T:t∈Ioo a b) :
      HasDerivAt W (Real.exp ((-2*K)*τ t)*(2*max (y t) 0*dy t-2*K*dτ t*P (y t))) t := by
    have N := (((DT t T).const_mul (-2*K)).exp).mul
      ((actual_positive_square_true_derivative (y t)).comp t (DY t T))
    apply N.congr_deriv
    dsimp only [P,Function.comp_apply]
    ring
  have B (t:ℝ) (T:t∈Ioo a b) :
      2*max (y t) 0*dy t-2*K*dτ t*P (y t)≤0 := by
    by_cases E:y t≤0
    · simp [P,actualPositiveSquare,max_eq_right E]
    · have e := lt_of_not_ge E
      have Kd := H t T
      rw [abs_of_pos e] at Kd
      unfold P actualPositiveSquare
      rw [max_eq_left e.le]
      have N : 0≤2*y t := mul_nonneg (by norm_num) e.le
      have L := mul_le_mul_of_nonneg_left Kd N
      nlinarith only [L]
  have mono : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) WC
    · rw [interior_Icc]
      exact fun t T=>(D t T).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t T
      rw [(D t T).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (B t T)
  have V := mono (show a∈Icc a b from ⟨le_rfl,AB⟩)
    (show b∈Icc a b from ⟨AB,le_rfl⟩) AB
  have W0 : W a=0 := by simp [W,P,actualPositiveSquare,max_eq_right Ya]
  rw [W0] at V
  by_contra! h
  have Z : 0<W b := mul_pos (Real.exp_pos _) (sq_pos_of_pos (by simpa only [max_eq_left h.le] using h))
  exact (not_lt_of_ge V) Z

theorem actual_root_forward_strict_negative_from_physical_clock
    (y τ dy dτ:ℝ→ℝ) (a b K:ℝ) (AB:a≤b)
    (Y:ContinuousOn y (Icc a b)) (Q:ContinuousOn τ (Icc a b))
    (DY:∀x∈Ioo a b,HasDerivAt y (dy x) x)
    (DT:∀x∈Ioo a b,HasDerivAt τ (dτ x) x)
    (H:∀x∈Ioo a b,dy x≤K * |y x| * dτ x)
    (Ya:y a<0) : y b<0 := by
  by_contra! hb
  let f:=fun s:ℝ=>a+b-s
  have F : ∀s∈Icc a b,f s∈Icc a b := by
    intro s S
    exact ⟨by unfold f;linarith only [S.2],by unfold f;linarith only [S.1]⟩
  have J : ∀s∈Ioo a b,f s∈Ioo a b := by
    intro s S
    exact ⟨by unfold f;linarith only [S.2],by unfold f;linarith only [S.1]⟩
  have fa : f a=b := by unfold f;ring
  have fb : f b=a := by unfold f;ring
  have FD (s:ℝ) : HasDerivAt f (-1) s := by
    simpa only [f,id_eq,zero_sub] using (hasDerivAt_id s).const_sub (a+b)
  have FC : Continuous f := continuous_const.sub continuous_id
  have rev (u du:ℝ→ℝ) (U:∀s∈Ioo a b,HasDerivAt u (du s) s) (s:ℝ) (S:s∈Ioo a b) :
      HasDerivAt (fun t=>-u (f t)) (du (f s)) s := by
    have V : HasDerivAt (-(u ∘ f)) (-(du (f s)*(-1))) s :=
      ((U (f s) (J s S)).comp s (FD s)).neg
    change HasDerivAt (fun t=>-u (f t)) (-(du (f s)*(-1))) s at V
    rw [mul_neg_one,neg_neg] at V
    exact V
  have R := actual_root_forward_nonpositive_from_physical_clock
    (fun s=>-y (f s)) (fun s=>-τ (f s)) (dy ∘ f) (dτ ∘ f) a b K AB
    (Y.neg.comp FC.continuousOn F) (Q.neg.comp FC.continuousOn F)
    (rev y dy DY) (rev τ dτ DT)
    (fun s S=>by simpa only [Function.comp_apply,abs_neg] using H (f s) (J s S))
    (by rw [fa];exact neg_nonpos.mpr hb)
  rw [fb] at R
  exact (not_lt_of_ge (neg_nonpos.mp R)) Ya

end
end EMClassification.ConverseCut
#print axioms EMClassification.ConverseCut.actual_positive_square_true_derivative
#print axioms EMClassification.ConverseCut.actual_root_forward_nonpositive_from_physical_clock
#print axioms EMClassification.ConverseCut.actual_root_forward_strict_negative_from_physical_clock
