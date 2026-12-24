import integration_tod3.SpinActualCubeMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real three-dimensional L¹-to-uniform estimate in the product
coordinates of the actual cube. It uses the mixed derivative once,
recovers the value by three FTC identities, and measures the whole
right hand side in the original product Lebesgue measure. -/
namespace EMClassification.Tod3.SpinCompactness

open Set MeasureTheory
noncomputable section

theorem actual_cube_tripleFTC
    (u u₁ u₁₂ u₁₂₃ : CubePoint→ℝ)
    (x y z a b c : ℝ) (ha : a≤x) (hb : b≤y) (hc : c≤z)
    (p₀ : u ((a,y),z)=0)
    (p₁ : ∀ t,u₁ ((t,b),z)=0)
    (p₂ : ∀ t r,u₁₂ ((t,r),c)=0)
    (c₁ : Continuous u₁) (c₂ : Continuous u₁₂) (c₃ : Continuous u₁₂₃)
    (D₁ : ∀ t r s,HasDerivAt (fun v=>u ((v,r),s)) (u₁ ((t,r),s)) t)
    (D₂ : ∀ t r s,HasDerivAt (fun v=>u₁ ((t,v),s)) (u₁₂ ((t,r),s)) r)
    (D₃ : ∀ t r s,HasDerivAt (fun v=>u₁₂ ((t,r),v)) (u₁₂₃ ((t,r),s)) s)
    (i₃ : Integrable u₁₂₃ cubeLebesgue) :
    |u ((x,y),z)|≤∫ p,|u₁₂₃ p| ∂cubeLebesgue := by
  have F₁ : (∫ t in Ioc a x,u₁ ((t,y),z))=u ((x,y),z) := by
    have C : Continuous (fun t=>u₁ ((t,y),z)) :=
      c₁.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=a) (b:=x) (fun t _=>D₁ t y z) (C.intervalIntegrable a x)
    rw [intervalIntegral.integral_of_le ha,p₀,sub_zero] at F
    exact F
  have F₂ (t : ℝ) : (∫ r in Ioc b y,u₁₂ ((t,r),z))=u₁ ((t,y),z) := by
    have C : Continuous (fun r=>u₁₂ ((t,r),z)) :=
      c₂.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=b) (b:=y) (fun r _=>D₂ t r z) (C.intervalIntegrable b y)
    rw [intervalIntegral.integral_of_le hb,p₁ t,sub_zero] at F
    exact F
  have F₃ (t r : ℝ) : (∫ s in Ioc c z,u₁₂₃ ((t,r),s))=u₁₂ ((t,r),z) := by
    have C : Continuous (fun s=>u₁₂₃ ((t,r),s)) :=
      c₃.comp (continuous_const.prodMk continuous_id)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=c) (b:=z) (fun s _=>D₃ t r s) (C.intervalIntegrable c z)
    rw [intervalIntegral.integral_of_le hc,p₂ t r,sub_zero] at F
    exact F
  let μ := (volume : Measure ℝ).restrict (Ioc a x)
  let ν := (volume : Measure ℝ).restrict (Ioc b y)
  let σ := (volume : Measure ℝ).restrict (Ioc c z)
  let B := (Ioc a x ×ˢ Ioc b y) ×ˢ Ioc c z
  have M : (μ.prod ν).prod σ=cubeLebesgue.restrict B := by
    unfold μ ν σ B cubeLebesgue
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have I : Integrable u₁₂₃ ((μ.prod ν).prod σ) := by rw [M]; exact i₃.integrableOn
  have J := (integral_prod _ I).trans (integral_prod _ I.integral_prod_left)
  change (∫ p,u₁₂₃ p ∂(μ.prod ν).prod σ)=
    ∫ t,∫ r,∫ s,u₁₂₃ ((t,r),s) ∂σ ∂ν ∂μ at J
  change ∀ t r,(∫ s,u₁₂₃ ((t,r),s) ∂σ)=_ at F₃
  change ∀ t,(∫ r,u₁₂ ((t,r),z) ∂ν)=_ at F₂
  change (∫ t,u₁ ((t,y),z) ∂μ)=_ at F₁
  simp_rw [F₃,F₂,F₁,M] at J
  calc
    |u ((x,y),z)|=|∫ p in B,u₁₂₃ p ∂cubeLebesgue| := congrArg abs J.symm
    _≤∫ p in B,|u₁₂₃ p| ∂cubeLebesgue := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=cubeLebesgue.restrict B) u₁₂₃
    _≤∫ p,|u₁₂₃ p| ∂cubeLebesgue := setIntegral_le_integral i₃.abs (ae_of_all _ (fun x=>abs_nonneg (u₁₂₃ x)))

#print axioms actual_cube_tripleFTC
end
end EMClassification.Tod3.SpinCompactness

