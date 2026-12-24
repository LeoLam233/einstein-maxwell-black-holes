import TOD4_GRAPH_NORMAL_SPATIAL_LAPSE_PAIRS_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The mass boundary integrand is best estimated as one half
the derivative of the exact lapse square, so no independent
square-root or outward-sign error is inserted. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

def actualLapseConormalSquare (f θ : ℝ→ℝ) (t : ℝ) : ℝ := f t/(1-θ t)

theorem actualLapse_normal_flux_exact_of_conormal
    (N f θ : ℝ→ℝ) (t n' f' θ' : ℝ)
    (hN : HasDerivAt N n' t) (hF : HasDerivAt f f' t)
    (hΘ : HasDerivAt θ θ' t) (hDen : 1-θ t≠0)
    (hSquare : (fun s=>N s^2)=ᶠ[𝓝 t] actualLapseConormalSquare f θ) :
    N t*n'=(f'*(1-θ t)+f t*θ')/(2*(1-θ t)^2) := by
  have hn : HasDerivAt (fun s=>N s^2) (2*N t*n') t := by
    have Q := hN.fun_pow 2
    convert Q using 1; ring
  have ht : HasDerivAt (fun s=>1-θ s) (-θ') t := by
    have E := (hasDerivAt_const t (1:ℝ)).sub hΘ
    have R : ((fun _ : ℝ=>(1:ℝ))-θ)=(fun s=>1-θ s) := by funext s; rfl
    rw [←R]
    simpa only [zero_sub] using E
  have hu : HasDerivAt (actualLapseConormalSquare f θ)
      ((f'*(1-θ t)+f t*θ')/(1-θ t)^2) t := by
    have Q := hF.div ht hDen
    refine Q.congr_deriv ?_
    ring
  have H := (hn.congr_of_eventuallyEq hSquare.symm).unique hu
  have hD₀ : (1-θ t)^2≠0 := pow_ne_zero _ hDen
  have R :(f'*(1-θ t)+f t*θ')/(1-θ t)^2 =
      2*((f'*(1-θ t)+f t*θ')/(2*(1-θ t)^2)) := by field_simp
  rw [R] at H
  linarith only [H]

theorem actualLapse_normal_flux_leading_difference
    (v f θ df dθ : ℝ) (hθ : |θ|≤1/2)
    (hRead : v=(df*(1-θ)+f*dθ)/(2*(1-θ)^2)) :
    |v-df/2|≤|df| * |θ| + 2 * |f| * |dθ| := by
  have d0 : 1/2≤1-θ := by linarith only [(le_abs_self _).trans hθ]
  have d1 : 0<1-θ := (by norm_num : (0:ℝ)<1/2).trans_le d0
  have R : v-df/2=df*θ/(2*(1-θ))+f*dθ/(2*(1-θ)^2) := by
    rw [hRead]
    field_simp [d1.ne']
    ring
  have d2 : 1≤2*(1-θ) := by linarith only [d0]
  have d3 : (1/2:ℝ)≤2*(1-θ)^2 := by nlinarith only [d0,mul_nonneg (sub_nonneg.mpr d0) (show 0≤(1-θ)+1/2 by linarith)]
  rw [R]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<2*(1-θ))]
    exact div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) d2
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<2*(1-θ)^2)]
    apply (div_le_iff₀ (by positivity : 0<2*(1-θ)^2)).mpr
    have H := mul_le_mul_of_nonneg_left d3 (show 0≤2 * |f| * |dθ| by positivity)
    nlinarith only [H]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualLapse_normal_flux_exact_of_conormal
#print axioms EMClassification.Tod4.actualLapse_normal_flux_leading_difference