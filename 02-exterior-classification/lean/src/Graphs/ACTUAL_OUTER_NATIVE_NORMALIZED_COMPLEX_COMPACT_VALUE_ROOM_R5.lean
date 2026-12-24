import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ERNST_COMPLEX_NORMALIZED_SCALARS_R4
import integration_tod3.RestActualQuantitativeErnstComplex
import TOD4_GRAPH_ACTUAL_OUTER_SAME_LOG_TAIL_SCALED_FINITE_WORDS_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section

/-- The log remainder is eventually smaller than one original radial
power; the proof picks an explicit radius independent of all directions. -/
theorem actualOuter_original_log_over_radius_small_in_all_directions
    (K : ℝ) (K0 : 0≤K) :
    ∃ A≥2,∀ r>A,K*((1+Real.log r)/r)≤1 := by
  let A := (12*(K+1))^2
  have P : 12≤12*(K+1) := by linarith only [K0]
  have A2 : 2≤A := by
    dsimp only [A]
    nlinarith only [P,sq_nonneg (12*(K+1)-12)]
  refine ⟨A,A2,fun r R=>?_⟩
  have r0 : 0<r := (by norm_num : (0:ℝ)<2).trans_le (A2.trans R.le)
  let a := Real.sqrt r
  have a0 : 0<a := Real.sqrt_pos.mpr r0
  have q : a^2=r := Real.sq_sqrt r0.le
  have B : 12*(K+1)≤a := by
    have hh := Real.sqrt_le_sqrt R.le
    change Real.sqrt ((12*(K+1))^2)≤a at hh
    rwa [Real.sqrt_sq (by linarith only [P])] at hh
  have a1 : 1≤a := by linarith only [B,P]
  have lr : Real.log r=2*Real.log a := by
    calc
      _=Real.log (a^2) := congrArg Real.log q.symm
      _=_ := by rw [Real.log_pow]; norm_num
  have l : Real.log r≤2*a := by
    rw [lr]
    linarith only [Real.log_le_sub_one_of_pos a0]
  have f : K*(1+Real.log r)≤(3*K)*a := by
    calc
      _≤K*(3*a) := mul_le_mul_of_nonneg_left (by linarith only [a1,l]) K0
      _=_ := by ring
  have t : (3*K)*a≤a^2 := by
    calc
      _≤a*a := mul_le_mul_of_nonneg_right (by linarith only [K0,B]) a0.le
      _=_ := by ring
  rw [←mul_div_assoc,div_le_iff₀ r0,one_mul]
  exact f.trans (t.trans_eq q)

/-- The normalized complex Ernst/Maxwell input on the true fixed
annulus remains in a fixed compact reciprocal chamber. The estimate
uses the same original critical log expansion at each actual sample. -/
theorem actualOuter_original_complex_Ernst_annular_values_stay_off_zero
    (E Φ : SpaceModel→ℂ) (β : ℂ) (R K : ℝ) (K0 : 0≤K)
    (W : ∀ x : SpaceModel,R<‖x‖→ restActualComplexCriticalFirstAt E Φ 2 β K x) :
    ∃ A≥2,∀ x y : SpaceModel,A<‖x‖→y∈ball (0:SpaceModel) 2→
      let r := ‖x‖
      let w := actualGraphOuterDilation x (r/4) y
      let U := (r:ℂ)*actualWeakErnstU E w
      let F := (r:ℂ)*Φ w
      1/4≤U.re ∧ ‖U‖≤3 ∧ ‖F‖≤2*(‖β‖+1) ∧ 0≤r⁻¹ ∧ r⁻¹≤1 := by
  obtain ⟨A,A2,T⟩ := actualOuter_original_log_over_radius_small_in_all_directions K K0
  let B := max A (max R 0)
  have BB : A≤B := le_max_left _ _
  refine ⟨2*B,by linarith only [BB,A2],fun x y X Y=>?_⟩
  let r := ‖x‖
  let w := actualGraphOuterDilation x (r/4) y
  let s := ‖w‖
  have r0 : 0<r := by change 2*B<r at X; linarith only [BB,A2,X]
  have RS : r/2≤s ∧ s≤2*r := rest_actual_outer_affine_annulus_comparability x y r0 Y
  have S : B<s := by change 2*B<r at X; linarith only [X,RS.1]
  have s0 : 0<s := by linarith only [S,BB,A2]
  have bR : R≤B := (le_max_left _ _).trans (le_max_right _ _)
  have J := W w (bR.trans_lt S)
  have l := T s (BB.trans_lt S)
  have err : K*((1+Real.log s)/s^2)≤1/s := by
    have h := mul_le_mul_of_nonneg_right l (inv_nonneg.mpr s0.le)
    convert h using 1 <;> field_simp [s0.ne']
  let δ := E w-1+((2/s:ℝ):ℂ)
  have D : ‖δ‖≤1/s := J.1.trans err
  have P : ‖Φ w-β/(s:ℂ)‖≤1/s := J.2.1.trans err
  have DR : |(E w).re-1+2/s|≤1/s := by
    simpa only [δ,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm δ).trans D
  let u := actualWeakErnstU E w
  have ur : u.re=(1-(E w).re)/2 := by
    dsimp only [u,actualWeakErnstU]
    change (((1-E w) : ℂ) / ((2:ℝ):ℂ)).re=_
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.sub_re,Complex.one_re,div_eq_mul_inv]
  have ul : 1/(2*s)≤u.re := by
    rw [ur,show 1/(2*s)= (1/s)/2 by ring]
    have H := (abs_le.mp DR).2
    rw [show (2:ℝ)/s=2*(1/s) by ring] at H
    linarith only [H]
  have uu : ‖u‖≤3/(2*s) := by
    dsimp only [u,actualWeakErnstU]
    have F : 1-E w=((2/s:ℝ):ℂ)-δ := by dsimp only [δ]; ring
    rw [F,norm_div,show ‖(2:ℂ)‖=2 by
      change ‖((2:ℝ):ℂ)‖=2
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have H := (norm_sub_le ((2/s:ℝ):ℂ) δ).trans (add_le_add (le_refl ‖((2/s:ℝ):ℂ)‖) D)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at H
    convert H using 1; field_simp [s0.ne']; ring
  have fp : ‖Φ w‖≤(‖β‖+1)/s := by
    have D₁ := norm_sub_le (Φ w-β/(s:ℂ)) (-β/(s:ℂ))
    rw [show Φ w-β/(s:ℂ)-(-β/(s:ℂ))=Φ w by ring,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos s0] at D₁
    calc
      _≤1/s+‖β‖/s := D₁.trans (by gcongr)
      _=_ := by ring
  have ratioLo : 1/2≤r/s := (le_div_iff₀ s0).mpr (by linarith only [RS.2])
  have ratioHi : r/s≤2 := (div_le_iff₀ s0).mpr (by linarith only [RS.1])
  change 1/4≤((r:ℂ)*u).re ∧ ‖(r:ℂ)*u‖≤3 ∧ ‖(r:ℂ)*Φ w‖≤2*(‖β‖+1) ∧
    0≤r⁻¹ ∧ r⁻¹≤1
  have r1 : 1≤r := by change 2*B<r at X; linarith only [BB,A2,X]
  refine ⟨?_,?_,?_,inv_nonneg.mpr r0.le,?_⟩
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    calc
      _≤(r/s)/2 := by linarith only [ratioLo]
      _=r*(1/(2*s)) := by ring
      _≤_ := mul_le_mul_of_nonneg_left ul r0.le
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0]
    calc
      _≤r*(3/(2*s)) := mul_le_mul_of_nonneg_left uu r0.le
      _=3*(r/s)/2 := by ring
      _≤_ := by linarith only [ratioHi]
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0]
    calc
      _≤r*((‖β‖+1)/s) := mul_le_mul_of_nonneg_left fp r0.le
      _=r/s*(‖β‖+1) := by ring
      _≤_ := mul_le_mul_of_nonneg_right ratioHi (by positivity)
  · rw [←one_div,div_le_iff₀ r0,one_mul]
    exact r1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_log_over_radius_small_in_all_directions
#print axioms EMClassification.Tod4.actualOuter_original_complex_Ernst_annular_values_stay_off_zero
