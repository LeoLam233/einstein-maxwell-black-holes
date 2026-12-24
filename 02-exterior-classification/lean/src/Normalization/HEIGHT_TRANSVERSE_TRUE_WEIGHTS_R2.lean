import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two C30R integrated slope budgets on the real Euclidean
plane: the horizontal budget decays like R⁻δ, and the vertical
one is uniformly small at height Z independent of the endpoint. -/
namespace EMClassification
open Set Filter Function MeasureTheory
noncomputable section
set_option maxRecDepth 3660
set_option maxHeartbeats 2500000

theorem norm_height_true_horizontal_radial_price
    (Z δ : ℝ) (hZ : 0<Z) (hδ : 0<δ) (hδ₁ : δ<1) (x : NormPlane) :
    (∫s in (0:ℝ)..1,(normTransverseRadius Z (s • x))^(-δ))≤
      (normTransverseRadius Z x)^(-δ)/(1-δ) := by
  let R := normTransverseRadius Z x
  let g := fun s:ℝ=>normTransverseRadius Z (s • x)
  let f := fun s:ℝ=>(g s)^(-δ)
  have rg (s : ℝ) : 0<g s := norm_transverse_radius_positive Z hZ (s • x)
  have rp : 0<R := norm_transverse_radius_positive Z hZ x
  have cg : Continuous g := by
    unfold g normTransverseRadius
    fun_prop
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    (fun s=>cg.continuousAt.rpow_const (Or.inl (rg s).ne'))
  have pδ : -1< -δ := by linarith only [hδ₁]
  have P := intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=1) pδ
  have C : (∫s in (0:ℝ)..1,f s)≤∫s in (0:ℝ)..1,s^(-δ)*R^(-δ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (cf.intervalIntegrable 0 1) (P.mul_const _)
    intro s hs
    have a := norm_original_transverse_radius_ge_scaled_end Z x s hs.1.le hs.2.le
    have q := Real.rpow_le_rpow_of_nonpos (mul_pos hs.1 rp) a (by linarith only [hδ] : -δ≤0)
    change f s≤(s*R)^(-δ) at q
    rwa [Real.mul_rpow hs.1.le rp.le] at q
  rw [intervalIntegral.integral_mul_const,integral_rpow (Or.inl pδ),
    show -δ+1=1-δ by ring,Real.one_rpow,Real.zero_rpow (sub_pos.mpr hδ₁).ne',sub_zero] at C
  exact C.trans_eq (by ring)

theorem norm_height_true_vertical_radial_price
    (Z δ : ℝ) (hZ : 0<Z) (hδ : 0<δ) (x : NormPlane) :
    (∫s in (0:ℝ)..1,normOriginalPlanarRadius x*(normTransverseRadius Z (s • x))^(-1-δ))≤
      (1+1/δ)*Z^(-δ) := by
  let ρ := normOriginalPlanarRadius x
  have hρ : 0≤ρ := Real.sqrt_nonneg _
  by_cases ez : ρ=0
  · change (∫s in (0:ℝ)..1,ρ*(normTransverseRadius Z (s • x))^(-1-δ))≤_
    simp only [ez,zero_mul,intervalIntegral.integral_zero]
    positivity
  have c : ρ≠0 := ez
  let f := fun s:ℝ=>(normLiftRadius Z s)^(-1-δ)
  have A := norm_lift_vertical_coefficient_uniform (Z:=Z) (a:=ρ) (δ:=δ) hZ hρ hδ
  have eq (s : ℝ) : normTransverseRadius Z (s • x)=normLiftRadius Z (ρ*s) := by
    rw [norm_original_transverse_radius_rescale,mul_comm s ρ]
  change (∫s in (0:ℝ)..1,ρ*(normTransverseRadius Z (s • x))^(-1-δ))≤_
  simp_rw [eq]
  change (∫s in (0:ℝ)..1,ρ*f (ρ*s))≤_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (f:=f) (a:=0) (b:=1) c]
  simp only [mul_zero,mul_one,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ c,one_mul]
  exact A

end
end EMClassification
#print axioms EMClassification.norm_height_true_horizontal_radial_price
#print axioms EMClassification.norm_height_true_vertical_radial_price
