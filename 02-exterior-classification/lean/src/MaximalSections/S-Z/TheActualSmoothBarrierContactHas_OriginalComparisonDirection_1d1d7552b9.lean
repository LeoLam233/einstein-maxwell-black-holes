import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The one-sided mean-value argument, without assuming a Taylor remainder
or that the first derivative is monotone before verifying its sign. -/
private theorem trueLineSecondDerivativeNonpositiveAtUpperContact
    (f : ℝ→ℝ) (M : IsLocalMax f 0)
    (D : ∀ᶠ a in 𝓝 (0:ℝ),DifferentiableAt ℝ f a)
    (h : ℝ) (DD : HasDerivAt (deriv f) h 0) : h≤0 := by
  by_contra! h₀
  have g0 := M.deriv_eq_zero
  have R : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t⁻¹ • (deriv f (0+t)-deriv f 0) :=
    DD.tendsto_slope_zero_right.eventually (Ioi_mem_nhds h₀)
  have B : ∀ᶠ t in 𝓝[>] (0:ℝ),0<deriv f t := by
    have P : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi (0:ℝ) := self_mem_nhdsWithin
    filter_upwards [R,P] with t R P
    have tp : 0<t := P
    rw [zero_add,g0,sub_zero,smul_eq_mul,inv_mul_eq_div] at R
    exact (div_pos_iff_of_pos_right tp).mp R
  have bx : {t : ℝ|0<deriv f t}∈𝓝[>] (0:ℝ) := B
  obtain ⟨r,r₀,rB⟩ := Metric.mem_nhdsWithin_iff.mp bx
  have m : ∀ᶠ t in 𝓝 (0:ℝ),f t≤f 0 := M
  have aE : {t : ℝ|DifferentiableAt ℝ f t ∧ f t≤f 0}∈𝓝 (0:ℝ) := D.and m
  obtain ⟨e,e₀,eB⟩ := Metric.mem_nhds_iff.mp aE
  let s : ℝ := min r e/2
  have s₀ : 0<s := half_pos (lt_min r₀ e₀)
  have sr : s<r := (half_lt_self (lt_min r₀ e₀)).trans_le (min_le_left _ _)
  have se : s<e := (half_lt_self (lt_min r₀ e₀)).trans_le (min_le_right _ _)
  have rd (t : ℝ) (T : t∈Icc (0:ℝ) s) : DifferentiableAt ℝ f t ∧ f t≤f 0 := by
    apply eB
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg T.1]
    exact T.2.trans_lt se
  obtain ⟨t,T,E⟩ := exists_deriv_eq_slope f s₀
    (fun t T=>(rd t T).1.continuousAt.continuousWithinAt)
    (fun t T=>(rd t (Ioo_subset_Icc_self T)).1.differentiableWithinAt)
  have pos : 0<deriv f t := by
    apply rB
    refine ⟨?_,T.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos T.1]
    exact T.2.trans sr
  have rE := (rd s ⟨s₀.le,le_rfl⟩).2
  rw [E,sub_zero] at pos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr rE) s₀.le)) pos

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original second jet at an actual barrier contact, in any physical
line direction. This is the Hessian of the same height difference, not
a sign assumption on a formal jet in the stationary normal equation. -/
theorem c30rTod5_a_genuine_upper_graph_contact_has_nonpositive_same_height_hessian_in_every_original_direction
    (f : V→ℝ) (q : V) (M : IsLocalMax f q)
    (D : ∀ᶠ y in 𝓝 q,DifferentiableAt ℝ f y)
    (H : V→L[ℝ](V→L[ℝ]ℝ)) (HD : HasFDerivAt (fderiv ℝ f) H q) :
    fderiv ℝ f q=0 ∧ ∀ w : V,H w w≤0 := by
  refine ⟨M.fderiv_eq_zero,fun w=>?_⟩
  let X (t : ℝ) := q+t • w
  let F := f ∘ X
  have X0 : X 0=q := by simp only [X,zero_smul,add_zero]
  have Xd (t : ℝ) : HasDerivAt X w t := by
    have T := ((hasDerivAt_id t).smul_const w).const_add q
    change HasDerivAt (fun a=>q+a • w) ((1:ℝ) • w) t at T
    simpa only [X,one_smul] using T
  have P : Tendsto X (𝓝 (0:ℝ)) (𝓝 q) := by
    have C := (Xd 0).continuousAt
    change Tendsto X (𝓝 0) (𝓝 (X 0)) at C
    rwa [X0] at C
  have D₁ : ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt F (fderiv ℝ f (X t) w) t := by
    filter_upwards [P.eventually D] with t T
    exact T.hasFDerivAt.comp_hasDerivAt t (Xd t)
  have Fn : ∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ F t := D₁.mono (fun _ t=>t.differentiableAt)
  have M' : IsLocalMax F 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ),f (X t)≤f (X 0)
    rw [X0]
    exact P.eventually (show ∀ᶠ z in 𝓝 q,f z≤f q from M)
  have face : HasDerivAt (fun t=>fderiv ℝ f (X t)) (H w) 0 :=
    (X0.symm ▸ HD).comp_hasDerivAt 0 (Xd 0)
  have face' : HasDerivAt (fun t=>fderiv ℝ f (X t) w) (H w w) 0 := by
    simpa only [map_zero,add_zero] using face.clm_apply (hasDerivAt_const (0:ℝ) w)
  have F₂ : HasDerivAt (deriv F) (H w w) 0 :=
    face'.congr_of_eventuallyEq (D₁.mono (fun _ t=>t.deriv))
  exact trueLineSecondDerivativeNonpositiveAtUpperContact F M' Fn _ F₂

/-- The contraction in any actual positive graph-symbol coframe has the
same nonpositive sign. The directions may be tilted, may mix the three
spatial coordinates, and are those of the original positive symbol. -/
theorem c30rTod5_the_same_true_upper_contact_hessian_has_nonpositive_positive_symbol_trace
    {ι : Type*} [Fintype ι] (f : V→ℝ) (q : V) (M : IsLocalMax f q)
    (D : ∀ᶠ y in 𝓝 q,DifferentiableAt ℝ f y)
    (H : V→L[ℝ](V→L[ℝ]ℝ)) (HD : HasFDerivAt (fderiv ℝ f) H q)
    (L : ι→V) (w : ι→ℝ) (W : ∀ i,0≤w i) :
    fderiv ℝ f q=0 ∧ (∑ i,w i*H (L i) (L i))≤0 := by
  obtain ⟨Z,P⟩ :=
    c30rTod5_a_genuine_upper_graph_contact_has_nonpositive_same_height_hessian_in_every_original_direction
      f q M D H HD
  exact ⟨Z,Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (W i) (P (L i)))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_true_upper_contact_hessian_has_nonpositive_positive_symbol_trace
