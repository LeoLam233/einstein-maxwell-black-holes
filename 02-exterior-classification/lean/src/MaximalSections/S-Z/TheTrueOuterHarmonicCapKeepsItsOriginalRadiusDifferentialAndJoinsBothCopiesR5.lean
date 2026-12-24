import C30RTod5StationaryPhysicalPlateauR2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

/-- The asymptotic coefficients of the actual sharp metric in the
original harmonic units: q₀∞=2s/(1+s), L∞=s(1+s)/2 and
D∞ L∞⁻²ᐟ³=s² L∞⁻²ᐟ³. No parameter-dependent chart is used. -/
def c30rTod5TrueADMEndQ (s : ℝ) : ℝ := 2*s/(1+s)
def c30rTod5TrueADMEndH (s : ℝ) : ℝ := s^2*(s*(1+s)/2)^(-(2:ℝ)/3)

/-- Keep the actual harmonic radius as a coefficient through
the interpolation, then freeze it near the real terminal sphere.
The radial *differential* is not the differential of this plateau. -/
def c30rTod5TrueOuterRadius (R r : ℝ) : ℝ :=
  let χ := Real.smoothTransition ((r-9*R/4)/(R/2))
  (1-χ)*r+χ*(3*R)

theorem c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions
    (R : ℝ) (RP : 0<R) :
    ContDiff ℝ ∞ (c30rTod5TrueOuterRadius R) ∧
    (∀ r,0<r→0<c30rTod5TrueOuterRadius R r) ∧
    (∀ r,r≤9*R/4→c30rTod5TrueOuterRadius R r=r) ∧
    (∀ r,11*R/4≤r→c30rTod5TrueOuterRadius R r=3*R) ∧
    ContDiff ℝ ∞ (fun v : ℝ=>c30rTod5TrueOuterRadius R (3*R-|v|)) := by
  let arg := fun r : ℝ=>(r-9*R/4)/(R/2)
  let χ := Real.smoothTransition∘arg
  have arS : ContDiff ℝ ∞ arg := (contDiff_id.sub contDiff_const).div_const _
  have χS : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp arS
  have bs : ContDiff ℝ ∞ (c30rTod5TrueOuterRadius R) :=
    (((contDiff_const (c:=(1:ℝ))).sub χS).mul contDiff_id).add (χS.mul contDiff_const)
  have pos (r : ℝ) (rP : 0<r) : 0<c30rTod5TrueOuterRadius R r := by
    change 0<(1-χ r)*r+χ r*(3*R)
    have lo : 0≤χ r := Real.smoothTransition.nonneg _
    have hi : χ r≤1 := Real.smoothTransition.le_one _
    by_cases h : 0<χ r
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) rP.le) (mul_pos h (by positivity))
    · rw [le_antisymm (le_of_not_gt h) lo,sub_zero,one_mul,zero_mul,add_zero]
      exact rP
  have low (r : ℝ) (h : r≤9*R/4) : c30rTod5TrueOuterRadius R r=r := by
    have x : arg r≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)
    change (1-Real.smoothTransition (arg r))*r+Real.smoothTransition (arg r)*(3*R)=r
    simp only [Real.smoothTransition.zero_of_nonpos x,sub_zero,one_mul,zero_mul,add_zero]
  have high (r : ℝ) (h : 11*R/4≤r) : c30rTod5TrueOuterRadius R r=3*R := by
    have r0 : 0<R/2 := half_pos RP
    have a : 1≤arg r := by
      change 1≤(r-9*R/4)/(R/2)
      apply (le_div_iff₀ r0).2
      linarith only [h]
    change (1-Real.smoothTransition (arg r))*r+Real.smoothTransition (arg r)*(3*R)=_
    simp only [Real.smoothTransition.one_of_one_le a,sub_self,zero_mul,one_mul,zero_add]
  refine ⟨bs,pos,low,high,?_⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases X : x=0
  · subst x
    apply (contDiffAt_const (c:=3*R)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<R/4 by positivity)] with y Y
    have a : |y|<R/4 := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using Y
    exact high _ (by linarith only [a])
  · rcases lt_or_gt_of_ne X with hn|hp
    · apply (bs.contDiffAt.comp x ((contDiffAt_const (c:=3*R)).add contDiffAt_id)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hn] with y Y
      rw [abs_of_neg Y,sub_neg_eq_add]
      rfl
    · apply (bs.contDiffAt.comp x ((contDiffAt_const (c:=3*R)).sub contDiffAt_id)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp] with y Y
      rw [abs_of_pos Y]
      rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One genuine polar angular chart's exact outer model. The metric's
time and radial units are the fixed, original harmonic ones. The
two copies use their own signed physical radial direction and
exactly the same angular and stationary labels. -/
def c30rTod5TrueHarmonicOuterCap
    (s R r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (u v : ℝ×ℝ×E) : ℝ :=
  -(c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2)*u.1*v.1+
    c30rTod5TrueADMEndH s*(u.2.1*v.2.1+(c30rTod5TrueOuterRadius R r)^2*γ u.2.2 v.2.2)

theorem c30rTod5_the_true_outer_cap_has_its_exact_flat_transition_signed_seam_and_both_real_radial_directions
    (s R : ℝ) (sP : 0<s) (RP : 0<R)
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (γP : ∀ u : E,u≠0→0<γ u u) :
    let H := c30rTod5TrueADMEndH s
    let Q := c30rTod5TrueADMEndQ s
    let K := c30rTod5TrueHarmonicOuterCap s R
    0<H ∧ 0<Q ∧
    (∀ r≤9*R/4,∀ u v,K r γ u v=-(H/Q^2)*u.1*v.1+H*(u.2.1*v.2.1+r^2*γ u.2.2 v.2.2)) ∧
    (∀ t : ℝ,|t|<R/4→∀ u v,K (3*R-|t|) γ u v=
        -(H/Q^2)*u.1*v.1+H*(u.2.1*v.2.1+(3*R)^2*γ u.2.2 v.2.2)) ∧
    (∀ t (u v : ℝ×ℝ×E),
      K (3*R-|-t|) γ (u.1,-u.2.1,u.2.2) (v.1,-v.2.1,v.2.2)=K (3*R-|t|) γ u v) ∧
    ∀ r,0<r→
      let ν : ℝ×ℝ×E := (-(Q^2/H),0,0)
      let vpos : ℝ×ℝ×E := (1,1/(2*Q),0)
      let vneg : ℝ×ℝ×E := (1,-(1/(2*Q)),0)
      (∀ v,K r γ ν v=v.1) ∧ K r γ ν ν<0 ∧
      (∀ v : ℝ×ℝ×E,v.1=0→v≠0→0<K r γ v v) ∧
      K r γ vpos vpos= -(3/4)*(H/Q^2) ∧ K r γ vneg vneg= -(3/4)*(H/Q^2) := by
  intro H Q K
  have HP : 0<H := mul_pos (sq_pos_of_pos sP) (Real.rpow_pos_of_pos (by positivity) _)
  have QP : 0<Q := div_pos (by positivity) (by positivity)
  obtain ⟨_,bp,lo,hi,_⟩ := c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions R RP
  refine ⟨HP,QP,?_,?_,?_,?_⟩
  · intro r Rr u v
    change -(H/Q^2)*u.1*v.1+H*(u.2.1*v.2.1+(c30rTod5TrueOuterRadius R r)^2*γ u.2.2 v.2.2)=_
    rw [lo r Rr]
  · intro t T u v
    change -(H/Q^2)*u.1*v.1+
      H*(u.2.1*v.2.1+(c30rTod5TrueOuterRadius R (3*R-|t|))^2*γ u.2.2 v.2.2)=_
    rw [hi _ (by linarith only [T])]
  · intro t u v
    rw [abs_neg]
    unfold K c30rTod5TrueHarmonicOuterCap
    dsimp only
    ring
  · intro r rP ν vpos vneg
    have Rr := bp r rP
    have cv (v : ℝ×ℝ×E) : K r γ ν v=v.1 := by
      unfold K c30rTod5TrueHarmonicOuterCap
      change -(H/Q^2)*(- (Q^2/H))*v.1+
        H*(0*v.2.1+(c30rTod5TrueOuterRadius R r)^2*γ 0 v.2.2)=_
      simp only [map_zero,ContinuousLinearMap.zero_apply,zero_mul,mul_zero,add_zero]
      field_simp [HP.ne',QP.ne']
    refine ⟨cv,?_,?_,?_,?_⟩
    · rw [cv]
      exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos QP) HP)
    · rintro ⟨t,ρ,v⟩ X Y
      change t=0 at X
      subst t
      change 0< -(H/Q^2)*0*0+
        H*(ρ*ρ+(c30rTod5TrueOuterRadius R r)^2*γ v v)
      simp only [mul_zero,zero_add]
      apply mul_pos HP
      by_cases W : v=0
      · subst v
        simp only [map_zero,ContinuousLinearMap.zero_apply,mul_zero,add_zero]
        exact mul_self_pos.mpr (fun J=>Y (by rw [J];rfl))
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg ρ) (mul_pos (sq_pos_of_pos Rr) (γP v W))
    · change -(H/Q^2)*1*1+H*((1/(2*Q))*(1/(2*Q))+(c30rTod5TrueOuterRadius R r)^2*γ 0 0)=_
      simp only [map_zero,ContinuousLinearMap.zero_apply,mul_zero,add_zero]
      field_simp [QP.ne'] <;> ring
    · change -(H/Q^2)*1*1+H*((-(1/(2*Q)))*(-(1/(2*Q)))+(c30rTod5TrueOuterRadius R r)^2*γ 0 0)=_
      simp only [map_zero,ContinuousLinearMap.zero_apply,mul_zero,add_zero]
      field_simp [QP.ne'] <;> ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions
#print axioms EMClassification.Tod4.c30rTod5_the_true_outer_cap_has_its_exact_flat_transition_signed_seam_and_both_real_radial_directions
