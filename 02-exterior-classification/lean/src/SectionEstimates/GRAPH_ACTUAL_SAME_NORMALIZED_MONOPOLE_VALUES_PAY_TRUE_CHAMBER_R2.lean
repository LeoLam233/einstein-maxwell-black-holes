import TOD4_GRAPH_ACTUAL_OUTER_SAME_COMPLEX_END_DATA_TO_TRUE_PRESSURE_FACTORS_R3
import integration_tod3.RestActualRemainderHessianLogStep
import integration_tod3.RestActualMassPoleHarmonic

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section

/-- Two original real logarithmic value remainders force uniform
closeness of the normalized complex monopole in all directions.
The logarithm is kept, and the tolerance may depend on the same
positive ADM mass. -/
theorem actualOuter_same_complex_monopole_two_real_log_values_uniform_in_angle
    (f : SpaceModel→ℂ) (β : ℂ) (ε : ℝ) (ε0 : 0<ε)
    (re : restActualOrdinaryLogRate (fun z=>(f z).re-restActualPureMonopole β.re z) 2)
    (im : restActualOrdinaryLogRate (fun z=>(f z).im-restActualPureMonopole β.im z) 2) :
    ∃ R≥2,∀ x : SpaceModel,R<‖x‖→‖(‖x‖:ℂ)*f x-β‖≤ε := by
  obtain ⟨A,a,a0,P⟩ := re
  obtain ⟨B,b,b0,Q⟩ := im
  let K := (a+b)/ε
  obtain ⟨T,T2,small⟩ := actualOuter_original_log_over_radius_small_in_all_directions K (by
    unfold K
    exact div_nonneg (add_nonneg a0 b0) ε0.le)
  let R := max T (max A B)
  refine ⟨R,T2.trans (le_max_left _ _),fun x X=>?_⟩
  let r := ‖x‖
  have Tlt : T<r := (le_max_left _ _).trans_lt X
  have r0 : 0<r := (by norm_num : (0:ℝ)<2).trans_le (T2.trans Tlt.le)
  have rc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr r0.ne'
  have p := P x (((le_max_left A B).trans (le_max_right T _)).trans_lt X)
  have q := Q x (((le_max_right A B).trans (le_max_right T _)).trans_lt X)
  have br : (β/(r:ℂ)).re=restActualPureMonopole β.re x := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  have bi : (β/(r:ℂ)).im=restActualPureMonopole β.im x := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add]
    rfl
  have F : ‖f x-β/(r:ℂ)‖≤(a+b)*((1+Real.log r)/r^2) := by
    apply (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans_eq
      (show a*((1+Real.log r)/r^2)+b*((1+Real.log r)/r^2)=(a+b)*((1+Real.log r)/r^2) by ring)
    · simpa only [Complex.sub_re,br] using p
    · simpa only [Complex.sub_im,bi] using q
  change ‖(r:ℂ)*f x-β‖≤ε
  rw [show (r:ℂ)*f x-β=(r:ℂ)*(f x-β/(r:ℂ)) by field_simp [rc],
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0]
  calc
    _≤r*((a+b)*((1+Real.log r)/r^2)) := mul_le_mul_of_nonneg_left F r0.le
    _=ε*(K*((1+Real.log r)/r)) := by unfold K; field_simp [ε0.ne',r0.ne']
    _≤ε := (mul_le_mul_of_nonneg_left (small r Tlt) ε0.le).trans_eq (mul_one _)

set_option maxHeartbeats 1100000 in
/-- Certify the fixed reciprocal chamber directly from the true
normalized values on the identical end. This certificate needs
only value estimates; first and higher Fréchet derivatives are
paid separately by the joint annular estimate. -/
theorem actualOuter_same_normalized_values_pay_own_physical_annular_chamber
    (E Φ : SpaceModel→ℂ) (β : ℂ) (R : ℝ) (R2 : 2≤R)
    (J : ∀ z : SpaceModel,R<‖z‖→
      ‖(‖z‖:ℂ)*actualWeakErnstU E z-1‖≤1/2 ∧ ‖(‖z‖:ℂ)*Φ z-β‖≤1) :
    let B := 2*(‖β‖+1)
    ∃ T≥2,∀ x : SpaceModel,T<‖x‖→MapsTo (actualOuterTrueAnnularErnstInput E Φ x)
      (ball 0 2) (actualOuterErnstPhysicalParameterCompact B) := by
  intro B
  let ε := actualOuterErnstParameterEpsilon B
  have ε0 : 0<ε := by unfold ε actualOuterErnstParameterEpsilon; positivity
  let T := max (2*R) ε⁻¹
  have T2 : 2≤T := (by linarith only [R2] : (2:ℝ)≤2*R).trans (le_max_left _ _)
  refine ⟨T,T2,fun x X y Y=>?_⟩
  let r := ‖x‖
  let z := actualGraphOuterDilation x (r/4) y
  let s := ‖z‖
  have r0 : 0<r := (by norm_num : (0:ℝ)<2).trans_le (T2.trans X.le)
  have ratios : r/2≤s ∧ s≤2*r := rest_actual_outer_affine_annulus_comparability x y r0 Y
  have zR : R<s := by
    have h : 2*R<r := (le_max_left _ _).trans_lt X
    linarith only [h,ratios.1]
  have s0 : 0<s := (half_pos r0).trans_le ratios.1
  have sC : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr s0.ne'
  have lo : 1/2≤r/s := (le_div_iff₀ s0).2 (by linarith only [ratios.2])
  have hi : r/s≤2 := (div_le_iff₀ s0).2 (by linarith only [ratios.1])
  have ratio0 : 0≤r/s := div_nonneg r0.le s0.le
  let u := (s:ℂ)*actualWeakErnstU E z
  let v := (s:ℂ)*Φ z
  have j := J z zR
  have reU : 1/2≤u.re := by
    have p := (Complex.abs_re_le_norm (u-1)).trans j.1
    rw [Complex.sub_re,Complex.one_re] at p
    linarith only [(abs_le.mp p).1]
  have nU : ‖u‖≤3/2 := by
    have b := (norm_add_le (u-1) (1:ℂ)).trans (add_le_add j.1 (le_refl _))
    rw [sub_add_cancel,norm_one] at b
    norm_num at b ⊢
    exact b
  have nV : ‖v‖≤‖β‖+1 := by
    have b := (norm_add_le (v-β) β).trans (add_le_add j.2 (le_refl _))
    rw [sub_add_cancel,add_comm] at b
    exact b
  have Q (v : ℂ) : (r:ℂ)*v=((r/s:ℝ):ℂ)*((s:ℂ)*v) := by
    rw [Complex.ofReal_div]; field_simp [sC]
  have cap : r⁻¹≤ε := by
    have b : ε⁻¹≤r := (le_max_right _ _).trans X.le
    have w := (inv_le_inv₀ r0 (inv_pos.mpr ε0)).2 b
    rwa [inv_inv] at w
  have A : 1/4≤((r:ℂ)*actualWeakErnstU E z).re := by
    rw [Q,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change 1/4≤(r/s)*u.re
    calc
      _=(1/2)*(1/2) := by norm_num
      _≤_ := mul_le_mul lo reU (by norm_num) ratio0
  have D : ‖(r:ℂ)*actualWeakErnstU E z‖≤3 := by
    rw [Q,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ratio0]
    change (r/s)*‖u‖≤3
    linarith only [mul_le_mul hi nU (norm_nonneg u) (by norm_num : (0:ℝ)≤2)]
  have Fs : ‖(r:ℂ)*Φ z‖≤B := by
    rw [Q,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ratio0]
    exact mul_le_mul hi nV (norm_nonneg _) (by norm_num)
  exact ⟨⟨⟨by rwa [mem_closedBall,dist_zero_right],A⟩,by rwa [mem_closedBall,dist_zero_right]⟩,
    inv_nonneg.mpr r0.le,cap⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_complex_monopole_two_real_log_values_uniform_in_angle
#print axioms EMClassification.Tod4.actualOuter_same_normalized_values_pay_own_physical_annular_chamber

