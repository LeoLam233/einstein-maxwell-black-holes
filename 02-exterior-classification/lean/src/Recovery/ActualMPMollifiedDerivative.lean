import integration_tod3.RecoveryActualMPMollifier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating the actual finite Lebesgue integral shifts the
derivative onto the one true smooth radial test, not onto the
unbounded near-puncture potential. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def actualMPMollified (ρ : ℝ) (W : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∫ y,W y*actualMPBump ρ (x-y)

def actualMPMollifiedDerivativeRead (ρ : ℝ) (W : SpaceModel→ℝ) (x y : SpaceModel) :
    SpaceModel→L[ℝ]ℝ :=
  W y • fderiv ℝ (actualMPBump ρ) (x-y)

theorem actual_MP_mollifier_base_upper (ρ : ℝ) (ρ0 : 0<ρ) (x : SpaceModel) :
    |actualMPBump ρ x|≤(ρ^3*actualMPBumpBaseMass)⁻¹ := by
  have P : 0≤(ρ^3*actualMPBumpBaseMass)⁻¹ := by positivity [actual_MP_bump_base_mass_positive]
  rw [actualMPBump,actualMPBumpBase,abs_mul,abs_of_nonneg P,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) P).trans_eq (mul_one _)

theorem actual_MP_mollified_hasFrDeriv_with_budget
    (C : ℝ)
    (B : ∀ (ρ : ℝ) (x : SpaceModel),0<ρ → ‖fderiv ℝ (actualMPBump ρ) x‖≤C/ρ^4)
    (ρ : ℝ) (ρ0 : 0<ρ) (W : SpaceModel→ℝ) (WI : Integrable W volume) (x : SpaceModel) :
    HasFDerivAt (actualMPMollified ρ W) (∫ y,actualMPMollifiedDerivativeRead ρ W x y) x ∧
      ‖∫ y,actualMPMollifiedDerivativeRead ρ W x y‖≤(C/ρ^4)*(∫ y,|W y|) := by
  let F := fun x y=>W y*actualMPBump ρ (x-y)
  let D := actualMPMollifiedDerivativeRead ρ W
  let g := fun y=>(C/ρ^4)*|W y|
  have sc := actual_MP_bump_smooth ρ
  have dc : Continuous (fderiv ℝ (actualMPBump ρ)) :=
    (((sc.of_le (by simp) : ContDiff ℝ 1 (actualMPBump ρ)).fderiv_right (m:=0) (by simp))).continuous
  have Fc (z : SpaceModel) : Continuous (fun y : SpaceModel=>actualMPBump ρ (z-y)) :=
    sc.continuous.comp (continuous_const.sub continuous_id)
  have Dc (z : SpaceModel) : Continuous (fun y : SpaceModel=>fderiv ℝ (actualMPBump ρ) (z-y)) :=
    dc.comp (continuous_const.sub continuous_id)
  have Fm (z : SpaceModel) : AEStronglyMeasurable (F z) volume :=
    WI.aestronglyMeasurable.mul (Fc z).aestronglyMeasurable
  have Dm (z : SpaceModel) : AEStronglyMeasurable (D z) volume :=
    WI.aestronglyMeasurable.smul (Dc z).aestronglyMeasurable
  have FI (z : SpaceModel) : Integrable (F z) volume := by
    let K := (ρ^3*actualMPBumpBaseMass)⁻¹
    have I : Integrable (fun y=>K*|W y|) volume := WI.abs.const_mul K
    refine I.mono' (Fm z) (Eventually.of_forall (fun y=>?_))
    show ‖W y * actualMPBump ρ (z-y)‖≤K*|W y|
    rw [Real.norm_eq_abs,abs_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (actual_MP_mollifier_base_upper ρ ρ0 _) (abs_nonneg _)
  have gI : Integrable g volume := WI.abs.const_mul _
  have bound (z y : SpaceModel) : ‖D z y‖≤g y := by
    unfold D actualMPMollifiedDerivativeRead g
    rw [norm_smul,Real.norm_eq_abs,mul_comm (C/ρ^4)]
    exact mul_le_mul_of_nonneg_left (B ρ _ ρ0) (abs_nonneg _)
  have diff (z y : SpaceModel) : HasFDerivAt (F · y) (D z y) z := by
    have s : HasFDerivAt (fun w : SpaceModel=>w-y) (ContinuousLinearMap.id ℝ SpaceModel) z :=
      (hasFDerivAt_id (𝕜:=ℝ) z).sub_const y
    have h := ((sc.differentiable (by simp) (z-y)).hasFDerivAt.comp z s).const_smul (W y)
    have e : W y • (actualMPBump ρ ∘ fun w : SpaceModel=>w-y)=(F · y) := by
      funext w
      rfl
    rw [e,ContinuousLinearMap.comp_id] at h
    exact h
  have H : HasFDerivAt (fun z=>∫ y,F z y) (∫ y,D x y) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) (μ:=volume) univ_mem
      (Eventually.of_forall Fm) (FI x) (Dm x)
      (Eventually.of_forall (fun y z _=>bound z y)) gI
      (Eventually.of_forall (fun y z _=>diff z y))
  refine ⟨H,?_⟩
  have DI : Integrable (D x) volume := gI.mono' (Dm x) (Eventually.of_forall (bound x))
  calc
    ‖∫ y,D x y‖≤∫ y,‖D x y‖ := norm_integral_le_integral_norm _
    _≤∫ y,g y := integral_mono_ae DI.norm gI (Eventually.of_forall (bound x))
    _=(C/ρ^4)*(∫ y,|W y|) := integral_const_mul _ _

#print axioms actual_MP_mollifier_base_upper
#print axioms actual_MP_mollified_hasFrDeriv_with_budget
end
end EMClassification.Tod3.Recovery

