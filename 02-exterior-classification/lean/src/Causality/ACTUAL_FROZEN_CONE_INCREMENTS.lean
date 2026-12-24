import CAUSAL_ACTUAL_CLOSED_CONE_DEVELOPMENT_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
namespace EMClassification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem actualFrozenCausalCone_closed
    (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (C : ℝ) :
    IsClosed (actualFrozenCausalCone T S C) :=
  (isClosed_le continuous_const T.continuous).inter
    (isClosed_le S.continuous.norm (continuous_const.mul T.continuous))

theorem actualFrozenCausalCone_smul_nonneg
    (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (C : ℝ)
    {v : E} (hv : v ∈ actualFrozenCausalCone T S C) {r : ℝ} (hr : 0 ≤ r) :
    r • v ∈ actualFrozenCausalCone T S C := by
  change 0 ≤ T (r • v) ∧ ‖S (r • v)‖ ≤ C * T (r • v)
  change 0 ≤ T v ∧ ‖S v‖ ≤ C * T v at hv
  simp only [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact ⟨mul_nonneg hr hv.1, (mul_le_mul_of_nonneg_left hv.2 hr).trans_eq (by ring)⟩

/-- All increments of the original coordinate curve stay in a common fixed
enclosing cone whenever its genuine derivatives are in that cone.
This includes closed endpoints. -/
theorem actualFrozenCausalCone_mem_increment
    (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (f f' : ℝ → E)
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hcone : ∀ t ∈ Ioo a b, f' t ∈ actualFrozenCausalCone T S C) :
    f b-f a ∈ actualFrozenCausalCone T S C := by
  let p (t : ℝ) := S (f t)
  let p' (t : ℝ) := S (f' t)
  have htc : ContinuousOn (fun t => T (f t)) (Icc a b) := T.continuous.comp_continuousOn hc
  have htd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r => T (f r)) (T (f' t)) t :=
    T.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  obtain ⟨t,ht,hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun r => T (f r)) (fun r => T (f' r)) hab htc htd
  have htime : 0 ≤ T (f b)-T (f a) := by
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hslope]
    exact mul_nonneg (hcone t ht).1 (sub_nonneg.mpr hab.le)
  let u := p b-p a
  have hproj (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt p (p' t) t :=
    S.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hpc : ContinuousOn p (Icc a b) := S.continuous.comp_continuousOn hc
  by_cases hu : u = 0
  · change 0 ≤ T (f b-f a) ∧ ‖S (f b-f a)‖ ≤ C * T (f b-f a)
    rw [map_sub,map_sub,show S (f b)-S (f a) = 0 from hu,norm_zero]
    exact ⟨htime,mul_nonneg hC htime⟩
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let A (r : ℝ) := ‖u‖ * C * T (f r) - (innerSL ℝ u) (p r)
  let A' (r : ℝ) := ‖u‖ * C * T (f' r) - (innerSL ℝ u) (p' r)
  have hAc : ContinuousOn A (Icc a b) :=
    (continuousOn_const.mul htc).sub ((innerSL ℝ u).continuous.comp_continuousOn hpc)
  have hAd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt A (A' r) r :=
    ((htd r hr).const_mul (‖u‖*C)).sub
      ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt r (hproj r hr))
  obtain ⟨r,hr,hs⟩ := exists_hasDerivAt_eq_slope A A' hab hAc hAd
  have hd' : 0 ≤ A' r := by
    have hh : |(innerSL ℝ u) (p' r)| ≤ ‖u‖ * ‖p' r‖ := abs_real_inner_le_norm u (p' r)
    have h₁ := (le_abs_self ((innerSL ℝ u) (p' r))).trans hh
    have h₂ := mul_le_mul_of_nonneg_left (hcone r hr).2 (norm_nonneg u)
    change ‖u‖ * ‖p' r‖ ≤ ‖u‖ * (C * T (f' r)) at h₂
    dsimp only [A']
    nlinarith only [h₁,h₂]
  have hdiff : 0 ≤ A b - A a := by
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hs]
    exact mul_nonneg hd' (sub_nonneg.mpr hab.le)
  have hsq : (innerSL ℝ u) (p b)-(innerSL ℝ u) (p a) = ‖u‖ ^ 2 := by
    rw [← map_sub]
    exact real_inner_self_eq_norm_sq u
  change 0 ≤ T (f b-f a) ∧ ‖S (f b-f a)‖ ≤ C * T (f b-f a)
  rw [map_sub,map_sub]
  refine ⟨htime,?_⟩
  change ‖u‖ ≤ C * (T (f b)-T (f a))
  apply le_of_mul_le_mul_left _ hup
  dsimp only [A] at hdiff
  nlinarith only [hdiff,hsq]

/-- Weak fixed-cone increments pass to the same physical coordinate limit.
No derivative of the approximating curves is passed to a limit. -/
theorem actualFrozenCausalCone_mem_limit_increment
    {I : Type*} {l : Filter I} [l.NeBot]
    (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (C : ℝ)
    (x y : I → E) (a b : E)
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (h : ∀ᶠ i in l, y i-x i ∈ actualFrozenCausalCone T S C) :
    b-a ∈ actualFrozenCausalCone T S C :=
  (actualFrozenCausalCone_closed T S C).mem_of_tendsto (hy.sub hx) h

end EMClassification

#print axioms EMClassification.actualFrozenCausalCone_closed
#print axioms EMClassification.actualFrozenCausalCone_smul_nonneg
#print axioms EMClassification.actualFrozenCausalCone_mem_increment
#print axioms EMClassification.actualFrozenCausalCone_mem_limit_increment
