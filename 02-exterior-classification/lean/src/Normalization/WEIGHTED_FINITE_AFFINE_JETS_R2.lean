import TOD2_NORM_FINITE_TWO_JET_SUM_R3
import TOD2_NORM_ACTUAL_LINEAR_ROTATION_WORDS_R4

/-! Ordinary O₂ under one fixed finite contraction. Values
keep the actual zeroth-order subtraction and all derivatives
are differentiating the actual functions, not tabulated jets. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2400000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

structure NormWeightedCartesianJet (f : E→ℝ) (c : ℝ) (x : E)
    (e₀ e₁ e₂ : ℝ) : Prop where
  reg : ContDiffAt ℝ 2 f x
  value : |f x-c|≤e₀
  first : ∀i:Ix3,|D f (endUnitAxis i) x|≤e₁
  second : ∀i j:Ix3,|D (D f (endUnitAxis i)) (endUnitAxis j) x|≤e₂

theorem norm_ordinary_partial_const_mul
    (k : ℝ) (f : E→ℝ) (x u : E) (hf : DifferentiableAt ℝ f x) :
    D (fun y=>k*f y) u x=k*D f u x := by
  rw [norm_actual_ordinary_partial_mul (fun _ : E=>k) f x u (differentiableAt_const k) hf]
  simp [normActualOrdinaryPartial]

theorem norm_weighted_cartesianJet_scale
    (k c : ℝ) (f : E→ℝ) (x : E) (e₀ e₁ e₂ : ℝ)
    (J : NormWeightedCartesianJet f c x e₀ e₁ e₂) :
    NormWeightedCartesianJet (fun y=>k*f y) (k*c) x (|k| * e₀) (|k| * e₁) (|k| * e₂) := by
  refine ⟨contDiffAt_const.mul J.reg,?_,?_,?_⟩
  · rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left J.value (abs_nonneg _)
  · intro i
    rw [norm_ordinary_partial_const_mul k f x _ (J.reg.differentiableAt (by decide)),abs_mul]
    exact mul_le_mul_of_nonneg_left (J.first i) (abs_nonneg _)
  · intro i j
    have q : D (fun y=>k*f y) (endUnitAxis i)=ᶠ[𝓝 x]
        (fun y=>k*D f (endUnitAxis i) y) := by
      filter_upwards [J.reg.eventually (by decide)] with y hy
      exact norm_ordinary_partial_const_mul k f y (endUnitAxis i) (hy.differentiableAt (by decide))
    have M : D (D (fun y=>k*f y) (endUnitAxis i)) (endUnitAxis j) x=
        k*D (D f (endUnitAxis i)) (endUnitAxis j) x :=
      (congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis j)) q.fderiv_eq).trans
      (norm_ordinary_partial_const_mul k (D f (endUnitAxis i)) x _ (norm_actual_ordinary_partial_C1 f x _ J.reg))
    rw [M,abs_mul]
    exact mul_le_mul_of_nonneg_left (J.second i j) (abs_nonneg _)

theorem norm_weighted_cartesianJet_sum {ι : Type*} (s : Finset ι)
    (f : ι→E→ℝ) (c : ι→ℝ) (x : E) (e₀ e₁ e₂ : ι→ℝ)
    (J : ∀a∈s,NormWeightedCartesianJet (f a) (c a) x (e₀ a) (e₁ a) (e₂ a)) :
    NormWeightedCartesianJet (fun y=>∑a∈s,f a y) (∑a∈s,c a) x
      (∑a∈s,e₀ a) (∑a∈s,e₁ a) (∑a∈s,e₂ a) := by
  have H : ContDiffAt ℝ 2 (fun y=>∑a∈s,f a y) x := by
    simpa only [Finset.sum_apply] using (ContDiffAt.sum (s:=s) (fun a ha=>(J a ha).reg))
  have d₀ (v : E) : D (fun y=>∑a∈s,f a y) v x=∑a∈s,D (f a) v x :=
    norm_actual_partial_finite_sum s f x v (fun a ha=>(J a ha).reg.differentiableAt (by decide))
  have ev : ∀ᶠ y in 𝓝 x,∀a∈s,ContDiffAt ℝ 1 (f a) y := by
    rw [s.eventually_all]
    exact fun a ha=>((J a ha).reg.of_le (by decide : (1:ℕ∞ω)≤2)).eventually (by decide)
  have d₂ (u v : E) :
      D (D (fun y=>∑a∈s,f a y) u) v x=∑a∈s,D (D (f a) u) v x := by
    have ee : D (fun y=>∑a∈s,f a y) u=ᶠ[𝓝 x] (fun y=>∑a∈s,D (f a) u y) :=
      ev.mono (fun y h=>norm_actual_partial_finite_sum s f y u
        (fun a ha=>(h a ha).differentiableAt (by decide)))
    exact (congrArg (fun L:E→L[ℝ]ℝ=>L v) ee.fderiv_eq).trans
      (norm_actual_partial_finite_sum s (fun a=>D (f a) u) x v
        (fun a ha=>norm_actual_ordinary_partial_C1 (f a) x u (J a ha).reg))
  refine ⟨H,?_,?_,?_⟩
  · rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).value))
  · intro i
    rw [d₀]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).first i))
  · intro i j
    rw [d₂]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).second i j))

theorem norm_weighted_cartesianJet_mono (f : E→ℝ) (c : ℝ) (x : E)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ)
    (H : NormWeightedCartesianJet f c x a₀ a₁ a₂) (e₀ : a₀≤b₀) (e₁ : a₁≤b₁) (e₂ : a₂≤b₂) :
    NormWeightedCartesianJet f c x b₀ b₁ b₂ :=
  ⟨H.reg,H.value.trans e₀,fun i=>(H.first i).trans e₁,fun i j=>(H.second i j).trans e₂⟩

theorem norm_weighted_cartesianJet_fixed_rotate (Q : E→L[ℝ]E)
    (q : ∀u:E,‖Q u‖=‖u‖) (f : E→ℝ) (c : ℝ) (x : E) (e₀ e₁ e₂ : ℝ)
    (J : NormWeightedCartesianJet f c (Q x) e₀ e₁ e₂) :
    NormWeightedCartesianJet (fun y=>f (Q y)) c x e₀ (3*e₁) (9*e₂) := by
  refine ⟨ContDiffAt.comp (g:=f) (f:=Q) x J.reg Q.contDiff.contDiffAt,J.value,?_,?_⟩
  · intro i
    exact (norm_actual_rotated_scalar_words_price f Q q x J.reg e₁ e₂ i i J.first J.second).1
  · intro i j
    exact (norm_actual_rotated_scalar_words_price f Q q x J.reg e₁ e₂ i j J.first J.second).2

end
end EMClassification
#print axioms EMClassification.norm_weighted_cartesianJet_scale
#print axioms EMClassification.norm_weighted_cartesianJet_sum
#print axioms EMClassification.norm_weighted_cartesianJet_fixed_rotate

