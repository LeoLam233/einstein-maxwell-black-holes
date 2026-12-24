import TOD6_HORIZON_UNIT_KERNEL_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_UNIFORM_VALUE_R4
import TOD6_HORIZON_SCALED_MOLLIFICATION_SUPPORT_R2

/-! Mollification of the actual C30R Newton datum. It keeps the
same sup and alpha seminorm, shifts the compact support by at
most its true radius, and converges at quantified speed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

def actualNewtonSmoothDatum (u : SpaceModel→ℝ) (r : ℝ) : SpaceModel→ℝ :=
  horizonScaledMollification u horizonUnitKernel r

theorem actualNewton_mollifier_Holder
    (u : SpaceModel→ℝ) (hu : Continuous u) (α C r : ℝ)
    (hold : ∀ x y,|u x-u y|≤C*‖x-y‖^α) (x y : SpaceModel) :
    |actualNewtonSmoothDatum u r x-actualNewtonSmoothDatum u r y|≤C*‖x-y‖^α := by
  obtain ⟨Kc,Kp,Ks,Km,_⟩ := horizonUnitKernel_props
  let K := horizonUnitKernel
  let X := fun z : SpaceModel=>u (x-r • z)*K z
  let Y := fun z : SpaceModel=>u (y-r • z)*K z
  have hX : Integrable X volume := horizonScaledMollification_integrable_section u K hu Kc Ks.continuous r x
  have hY : Integrable Y volume := horizonScaledMollification_integrable_section u K hu Kc Ks.continuous r y
  have hK : Integrable K volume := Ks.continuous.integrable_of_hasCompactSupport Kc
  change |(∫ z,X z)-(∫ z,Y z)|≤_
  rw [←integral_sub hX hY]
  calc
    _ ≤ ∫ z,|X z-Y z| := abs_integral_le_integral_abs
    _ ≤ ∫ z,(C*‖x-y‖^α)*K z := integral_mono (hX.sub hY).abs (hK.const_mul _) (fun z=>by
      change |u (x-r • z)*K z-u (y-r • z)*K z|≤_
      rw [←sub_mul,abs_mul,abs_of_nonneg (Kp z)]
      have H := hold (x-r • z) (y-r • z)
      rw [show (x-r • z)-(y-r • z)=x-y by abel] at H
      exact mul_le_mul_of_nonneg_right H (Kp z))
    _ = _ := by rw [integral_const_mul,Km,mul_one]

theorem actualNewton_mollifier_uniform_approximation
    (u : SpaceModel→ℝ) (hu : Continuous u) (α C r : ℝ) (hr : 0≤r)
    (hα : 0≤α) (hC : 0≤C) (hold : ∀ x y,|u x-u y|≤C*‖x-y‖^α) (x : SpaceModel) :
    |actualNewtonSmoothDatum u r x-u x|≤C*r^α := by
  obtain ⟨Kc,Kp,Ks,Km,Kz⟩ := horizonUnitKernel_props
  let K := horizonUnitKernel
  let X := fun z : SpaceModel=>u (x-r • z)*K z
  let Y := fun z : SpaceModel=>u x*K z
  have hX : Integrable X volume := horizonScaledMollification_integrable_section u K hu Kc Ks.continuous r x
  have hK : Integrable K volume := Ks.continuous.integrable_of_hasCompactSupport Kc
  have hY : Integrable Y volume := hK.const_mul _
  have read : (∫ z : SpaceModel,Y z)=u x := by
    unfold Y
    rw [integral_const_mul,Km,mul_one]
  change |(∫ z,X z)-u x|≤_
  rw [←read,←integral_sub hX hY]
  calc
    _ ≤ ∫ z,|X z-Y z| := abs_integral_le_integral_abs
    _ ≤ ∫ z,(C*r^α)*K z := integral_mono (hX.sub hY).abs (hK.const_mul _) (fun z=>by
      change |u (x-r • z)*K z-u x*K z|≤_
      rw [←sub_mul,abs_mul,abs_of_nonneg (Kp z)]
      by_cases hz : 1<‖z‖
      · simp [K,Kz z hz]
      · have H := hold (x-r • z) x
        rw [show x-r • z-x= -(r • z) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at H
        have E : (r*‖z‖)^α≤r^α :=
          Real.rpow_le_rpow (mul_nonneg hr (norm_nonneg z)) (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_gt hz) hr) hα
        exact mul_le_mul_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_left E hC)) (Kp z))
    _ = _ := by rw [integral_const_mul,Km,mul_one]

theorem actualNewton_mollifier_true_datum_bounds
    (u : SpaceModel→ℝ) (hu : Continuous u) (r S B : ℝ) (hr : 0<r)
    (hS : tsupport u⊆closedBall (0:SpaceModel) S) (hB : ∀ x,|u x|≤B) :
    ContDiff ℝ ∞ (actualNewtonSmoothDatum u r) ∧
      HasCompactSupport (actualNewtonSmoothDatum u r) ∧
      tsupport (actualNewtonSmoothDatum u r)⊆closedBall (0:SpaceModel) (S+r) ∧
      ∀ x,|actualNewtonSmoothDatum u r x|≤B := by
  obtain ⟨Kc,Kp,Ks,Km,Kz⟩ := horizonUnitKernel_props
  have U (y : SpaceModel) (hy : S<‖y-(0:SpaceModel)‖) : u y=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro q
    have h := hS q
    rw [mem_closedBall,dist_eq_norm] at h
    exact hy.not_ge h
  have H := horizonScaledMollification_compactly_supported u horizonUnitKernel (0:SpaceModel) hr.le U Kz
  refine ⟨horizonScaledMollification_contDiff u horizonUnitKernel hu Kc Ks hr.ne',
    H.2,?_,horizonScaledMollification_uniform_value u horizonUnitKernel hu Kc Ks.continuous Kp Km hB r⟩
  simpa only [actualNewtonSmoothDatum,mul_one] using H.1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_mollifier_Holder
#print axioms EMClassification.Tod4.actualNewton_mollifier_uniform_approximation
#print axioms EMClassification.Tod4.actualNewton_mollifier_true_datum_bounds
