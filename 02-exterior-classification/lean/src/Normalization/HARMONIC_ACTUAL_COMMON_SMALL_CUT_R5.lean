import TOD2_NORM_HARMONIC_ACTUAL_EXTERIOR_COEFFICIENT_CUT_R3
import TOD2_NORM_HARMONIC_ACTUAL_FIXED_BUMP_DERIVATIVE_R4

/-! Uniform cutoff for the actual coefficient matrix, drift and
right-hand sides. The source can be made small as well, by retaining
some of the given positive asymptotic power above 1+δ. -/
namespace EMClassification
open Set Filter Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_common_cut_arbitrarily_small
    {I:Type*} (f:I→SpaceModel→ℝ) (p:I→ℝ) (R₀ β α A ε:ℝ)
    (β0:0<β) (α0:0<α) (α1:α≤1) (A0:0≤A) (ε0:0<ε)
    (p0:∀i,0≤p i) (p2:∀i,p i≤2)
    (F:∀i,ContDiffOn ℝ ∞ (f i) {x:SpaceModel|R₀<‖x‖})
    (FV:∀i x,R₀<‖x‖→|f i x|≤A*normHarmonicRadius x^(-p i-β))
    (FD:∀i x,R₀<‖x‖→‖fderiv ℝ (f i) x‖≤A*normHarmonicRadius x^(-p i-β-1)) :
    let χ:=(normActualHarmonicFixedBump:SpaceModel→ℝ)
    ∃ R:ℝ,1≤R ∧ R₀<R ∧ ∀i,
      let u:=normActualHarmonicExteriorCoefficient χ (f i) R
      ContDiff ℝ ∞ u ∧ NormHarmonicSourcePrice (p i) α ε u ∧
        ∀x,2*R<‖x‖→u x=f i x := by
  intro χ
  obtain ⟨B,B0,BD⟩ := norm_actual_harmonic_fixed_bump_derivative_uniform
  obtain ⟨χS,_,χP,χD,χV,_⟩ := norm_actual_Harmonic_fixed_bump_support_and_Holder α α0 α1
  let K := (13:ℝ)*(1+3*B)*A
  have T : Tendsto (fun r:ℝ=>K*r^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop β0).const_mul K
  obtain ⟨S,ST⟩ := eventually_atTop.1 (T.eventually (Iio_mem_nhds ε0))
  let R:=max (max 1 (R₀+1)) S
  have RS : S≤R := le_max_right _ _
  have R1 : 1≤R := (le_max_left _ _).trans (le_max_left _ _)
  have RR : R₀<R := lt_of_lt_of_le (by linarith only) ((le_max_right _ _).trans (le_max_left _ _))
  have Rp : 0<R := zero_lt_one.trans_le R1
  refine ⟨R,R1,RR,fun i=>?_⟩
  let u:=normActualHarmonicExteriorCoefficient χ (f i) R
  let C:=(1+3*B)*A*R^(-β)
  have C0 : 0≤C := by unfold C;positivity
  obtain ⟨U,V,D⟩ := norm_actual_harmonic_exterior_cut_true_C1_price χ (f i)
    R R₀ (p i) β A B R1 RR (p0 i) β0.le A0 B0 χS χP χD χV BD (F i) (FV i) (FD i)
  have C₂ : (2:ℝ)^(p i+1)≤8 := by
    have J := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show p i+1≤3 by linarith only [p2 i])
    norm_num at J ⊢
    exact J
  have Cα : (2:ℝ)^α≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) α1
  have L : (1+(2:ℝ)^(p i+1)+2*(2:ℝ)^α)*C≤ε := by
    have M := mul_le_mul_of_nonneg_right (show 1+(2:ℝ)^(p i+1)+2*(2:ℝ)^α≤13 by
      linarith only [C₂,Cα]) C0
    have N : 13*C=K*R^(-β) := by unfold C K;ring
    exact M.trans ((N.trans_le (ST R RS).le))
  have H := norm_actual_harmonic_same_radius_first_derivative_price u (p i) α C
    (p0 i) α0.le α1 C0 (U.differentiable (by simp)) V D
  refine ⟨U,⟨?_,?_⟩,fun x X=>norm_actual_harmonic_exterior_cut_same χ (f i) R Rp χD x X⟩
  · intro x
    exact (H.1 x).trans (mul_le_mul_of_nonneg_right L
      (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
  · intro x y
    exact (H.2 x y).trans (mul_le_mul_of_nonneg_right L (by
      unfold normHarmonicPairPower
      have Q := le_min (norm_harmonic_radius_positive x).le (norm_harmonic_radius_positive y).le
      exact mul_nonneg (Real.rpow_nonneg Q _) (le_min zero_le_one (Real.rpow_nonneg (div_nonneg (norm_nonneg _) Q) _))))

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_common_cut_arbitrarily_small
