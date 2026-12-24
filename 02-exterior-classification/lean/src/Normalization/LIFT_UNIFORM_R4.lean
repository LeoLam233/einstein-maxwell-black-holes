import NORMALIZATION_RADIAL_ABSORPTION_R2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform C30R §2.3 transverse radial-graph prices. The large
endpoint disappears from the integrated vertical Lipschitz constant,
while one signed transverse factor gives the actual derivative decay. -/
namespace EMClassification
open Set Filter Function MeasureTheory
noncomputable section

def normLiftRadius (Z t : ℝ) : ℝ := Real.sqrt (Z^2+t^2)

theorem norm_lift_radius_coord_le (Z t : ℝ) : |Z|≤normLiftRadius Z t ∧ |t|≤normLiftRadius Z t := by
  have hz : 0≤normLiftRadius Z t := Real.sqrt_nonneg _
  have he : (normLiftRadius Z t)^2=Z^2+t^2 := Real.sq_sqrt (by positivity)
  exact ⟨by nlinarith [sq_abs Z,abs_nonneg Z,sq_nonneg t],
    by nlinarith [sq_abs t,abs_nonneg t,sq_nonneg Z]⟩

theorem norm_lift_radius_lipschitz_z (Z t y : ℝ) :
    |normLiftRadius (Z+y) t-normLiftRadius Z t|≤ |y| := by
  have up (Z y : ℝ) : normLiftRadius (Z+y) t≤normLiftRadius Z t+|y| := by
    have hR : 0≤normLiftRadius Z t := Real.sqrt_nonneg _
    have hS : 0≤normLiftRadius (Z+y) t := Real.sqrt_nonneg _
    have E : (normLiftRadius Z t)^2=Z^2+t^2 := Real.sq_sqrt (by positivity)
    have F : (normLiftRadius (Z+y) t)^2=(Z+y)^2+t^2 := Real.sq_sqrt (by positivity)
    have h := mul_le_mul_of_nonneg_right (norm_lift_radius_coord_le Z t).1 (abs_nonneg y)
    have h' : Z*y≤|Z| *|y| := by rw [←abs_mul];exact le_abs_self _
    have g : (normLiftRadius (Z+y) t)^2≤(normLiftRadius Z t+|y|)^2 := by
      nlinarith only [E,F,h,h',sq_abs y]
    by_contra! neg
    have pos : 0<normLiftRadius (Z+y) t + (normLiftRadius Z t+|y|) := by linarith only [neg,hR,hS,abs_nonneg y]
    nlinarith only [g,mul_pos (sub_pos.mpr neg) pos]
  have A := up Z y
  have B := up (Z+y) (-y)
  rw [add_neg_cancel_right,abs_neg] at B
  exact abs_le.mpr ⟨by linarith only [B],by linarith only [A]⟩

theorem norm_lift_radius_bootstrap {Z t y : ℝ} (h : |y|≤normLiftRadius Z t/2) :
    normLiftRadius Z t/2≤normLiftRadius (Z+y) t ∧
    normLiftRadius (Z+y) t≤(3/2)*normLiftRadius Z t := by
  obtain ⟨hl,hu⟩ := abs_le.mp ((norm_lift_radius_lipschitz_z Z t y).trans h)
  constructor <;> linarith only [hl,hu]

theorem norm_lift_vertical_coefficient_uniform {Z a δ : ℝ}
    (hZ : 0<Z) (ha : 0≤a) (hδ : 0<δ) :
    (∫t in (0:ℝ)..a,(normLiftRadius Z t)^(-1-δ))≤(1+1/δ)*Z^(-δ) := by
  let p := (-1-δ : ℝ)
  let f := fun t=> (normLiftRadius Z t)^p
  have hr (t : ℝ) : 0<normLiftRadius Z t :=
    hZ.trans_le ((show Z≤|Z| from le_abs_self Z).trans (norm_lift_radius_coord_le Z t).1)
  have cR : Continuous (normLiftRadius Z) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t=>
    cR.continuousAt.rpow_const (Or.inl (hr t).ne')
  have eZ : ∀t:ℝ,f t≤Z^p :=
    fun t=>Real.rpow_le_rpow_of_nonpos hZ
      ((le_abs_self Z).trans (norm_lift_radius_coord_le Z t).1) (by dsimp [p];linarith)
  have eT (t : ℝ) (ht : 0<t) : f t≤t^p :=
    Real.rpow_le_rpow_of_nonpos ht
      ((le_abs_self t).trans (norm_lift_radius_coord_le Z t).2) (by dsimp [p];linarith)
  have unitPrice : (∫t in (0:ℝ)..Z,f t)≤Z^(-δ) := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) hZ.le (cf.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=Z^p)) (fun t _=>eZ t)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    have eq : Z*Z^p=Z^(-δ) := by
      conv_lhs => enter [1]; rw [←Real.rpow_one Z]
      rw [←Real.rpow_add hZ]
      congr 1
      unfold p
      ring
    exact H.trans_eq eq
  by_cases hx : a≤Z
  · change (∫t in (0:ℝ)..a,f t)≤_
    have H := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl ha hx
      (Filter.Eventually.of_forall (fun _=>Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (cf.intervalIntegrable 0 Z)
    have hA : (∫t in (0:ℝ)..a,f t)≤(∫t in (0:ℝ)..Z,f t) := H
    have nn : 0≤(1/δ)*Z^(-δ) := by positivity
    exact hA.trans (unitPrice.trans (by linarith only [nn]))
  · have hZa : Z≤a := le_of_lt (lt_of_not_ge hx)
    have cp : ContinuousOn (fun t:ℝ=>t^p) (uIcc Z a) := by
      intro t ht
      rw [uIcc_of_le hZa] at ht
      exact (continuousAt_id.rpow_const (Or.inl (hZ.trans_le ht.1).ne')).continuousWithinAt
    have ht := intervalIntegral.integral_mono_on (μ:=volume) hZa (cf.intervalIntegrable _ _) cp.intervalIntegrable
      (fun t ht=>eT t (hZ.trans_le ht.1))
    change (∫t in (0:ℝ)..a,f t)≤_
    rw [←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 Z) (cf.intervalIntegrable Z a)]
    have z := killingTail_power_integral δ Z a hδ hZ hZa
    change (∫t in Z..a,t^p)≤Z^(-δ)/δ at z
    have := add_le_add unitPrice (ht.trans z)
    nlinarith only [this,show Z^(-δ)/δ=(1/δ)*Z^(-δ) by ring]

end
end EMClassification
#print axioms EMClassification.norm_lift_radius_lipschitz_z
#print axioms EMClassification.norm_lift_radius_bootstrap
#print axioms EMClassification.norm_lift_vertical_coefficient_uniform
