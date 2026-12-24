import integration_tod3.RecoveryActualGreenSphereSteps
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A genuine one-parameter radial mollifier on the written Euclidean
three-space; its operator norm derivative costs only the actual ρ⁻⁴. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Module
open scoped Topology ContDiff BigOperators
noncomputable section

def actualMPBumpBase (x : SpaceModel) : ℝ :=
  Real.smoothTransition (1-‖x‖^2)

def actualMPBumpBaseMass : ℝ := ∫ x,actualMPBumpBase x

def actualMPBump (ρ : ℝ) (x : SpaceModel) : ℝ :=
  (ρ^3 * actualMPBumpBaseMass)⁻¹ * actualMPBumpBase (ρ⁻¹ • x)

def actualMPBumpRadial (ρ r : ℝ) : ℝ :=
  (ρ^3 * actualMPBumpBaseMass)⁻¹ * Real.smoothTransition (1-(ρ⁻¹*r)^2)

theorem actual_MP_bump_base_smooth : ContDiff ℝ ∞ actualMPBumpBase :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem actual_MP_bump_base_zero (x : SpaceModel) (h : 1≤‖x‖) :
    actualMPBumpBase x=0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith only [h] : 0≤‖x‖+1)])

theorem actual_MP_bump_base_mass_positive : 0<actualMPBumpBaseMass := by
  have hc : Continuous actualMPBumpBase := actual_MP_bump_base_smooth.continuous
  have S : IsOpen (Function.support actualMPBumpBase) := hc.isOpen_support
  have N : (Function.support actualMPBumpBase).Nonempty :=
    ⟨0,by simp [Function.mem_support,actualMPBumpBase,Real.smoothTransition.one_of_one_le]⟩
  have K : HasCompactSupport actualMPBumpBase :=
    (isCompact_closedBall (0:SpaceModel) 1).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx=>by
        rw [mem_closedBall,dist_zero_right]
        exact le_of_not_gt (fun h=>hx (actual_MP_bump_base_zero x h.le))) isClosed_closedBall)
  unfold actualMPBumpBaseMass
  apply (integral_pos_iff_support_of_nonneg
    (fun x=>Real.smoothTransition.nonneg (1-‖x‖^2)) (hc.integrable_of_hasCompactSupport K)).mpr
  exact S.measure_pos volume N

theorem actual_MP_bump_radial_exact (ρ : ℝ) (ρ0 : 0<ρ) (x : SpaceModel) :
    actualMPBump ρ x=actualMPBumpRadial ρ ‖x‖ := by
  simp only [actualMPBump,actualMPBumpRadial,actualMPBumpBase,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ρ0)]

theorem actual_MP_bump_radial_zero (ρ r : ℝ) (ρ0 : 0<ρ) (hr : ρ≤r) :
    actualMPBumpRadial ρ r=0 := by
  have e : 1≤ρ⁻¹*r := (le_inv_mul_iff₀ ρ0).mpr (by simpa using hr)
  have e' : (ρ⁻¹*r)^2≥1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) (by linarith only [e] : 0≤ρ⁻¹*r+1)]
  rw [actualMPBumpRadial,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e'),mul_zero]

theorem actual_MP_bump_smooth (ρ : ℝ) : ContDiff ℝ ∞ (actualMPBump ρ) :=
  contDiff_const.mul (actual_MP_bump_base_smooth.comp (contDiff_id.const_smul _))

theorem actual_MP_bump_unit_mass (ρ : ℝ) (ρ0 : 0<ρ) :
    (∫ x,actualMPBump ρ x)=1 := by
  simp only [actualMPBump,integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume actualMPBumpBase ρ0.le]
  have dim : finrank ℝ SpaceModel=3 := by simp [SpaceModel]
  rw [dim,smul_eq_mul]
  change (ρ^3*actualMPBumpBaseMass)⁻¹*(ρ^3*actualMPBumpBaseMass)=1
  exact inv_mul_cancel₀ (by positivity [actual_MP_bump_base_mass_positive])

theorem actual_MP_bump_derivative_off_closed_ball
    (ρ : ℝ) (ρ0 : 0<ρ) (x : SpaceModel) (hx : ρ < ‖x‖) :
    fderiv ℝ (actualMPBump ρ) x=0 := by
  have h : ∀ᶠ y : SpaceModel in 𝓝 x,‖y‖∈Ioi ρ :=
    (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx))
  have E : actualMPBump ρ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := h.mono (fun y hy=>by
    rw [actual_MP_bump_radial_exact ρ ρ0,actual_MP_bump_radial_zero ρ _ ρ0 hy.le])
  exact E.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv)

theorem actual_MP_bump_derivative_uniform_scale :
    ∃ C : ℝ,0<C ∧ ∀ (ρ : ℝ) (x : SpaceModel),0<ρ →
      ‖fderiv ℝ (actualMPBump ρ) x‖≤C/ρ^4 := by
  have d : Continuous (fderiv ℝ actualMPBumpBase) :=
    (((actual_MP_bump_base_smooth.of_le (by simp) : ContDiff ℝ 1 actualMPBumpBase).fderiv_right (m:=0) (by simp))).continuous
  have Z (x : SpaceModel) (hx : 1<‖x‖) : fderiv ℝ actualMPBumpBase x=0 := by
    have h : ∀ᶠ y : SpaceModel in 𝓝 x,‖y‖∈Ioi (1:ℝ) :=
      (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx))
    have E : actualMPBumpBase=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
      h.mono (fun y hy=>actual_MP_bump_base_zero y hy.le)
    exact E.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0:SpaceModel) 1).image d).isBounded.exists_norm_le
  let A := max K 0+1
  have A0 : 0<A := by unfold A; linarith only [le_max_right K 0]
  have B (x : SpaceModel) : ‖fderiv ℝ actualMPBumpBase x‖≤A := by
    by_cases h : x∈closedBall (0:SpaceModel) 1
    · exact (hK _ ⟨x,h,rfl⟩).trans (by unfold A; linarith only [le_max_left K 0])
    · have q : 1<‖x‖ := lt_of_not_ge (fun k=>h (by simpa only [mem_closedBall,dist_zero_right] using k))
      rw [Z x q,norm_zero]
      exact A0.le
  have m := actual_MP_bump_base_mass_positive
  refine ⟨A/actualMPBumpBaseMass,div_pos A0 m,fun ρ x ρ0=>?_⟩
  let L := fderiv ℝ actualMPBumpBase (ρ⁻¹ • x)
  let T : SpaceModel→L[ℝ]SpaceModel := ρ⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
  have D : HasFDerivAt (fun y : SpaceModel=>ρ⁻¹ • y) T x := by
    have Tfun : (⇑T : SpaceModel→SpaceModel)=fun y=>ρ⁻¹ • y := by
      funext y
      simp only [T,smul_apply,ContinuousLinearMap.id_apply]
    exact Tfun ▸ T.hasFDerivAt
  have X := (((actual_MP_bump_base_smooth.differentiable (by simp) _).hasFDerivAt.comp x D).const_smul
    (ρ^3*actualMPBumpBaseMass)⁻¹).fderiv
  change fderiv ℝ (actualMPBump ρ) x=(ρ^3*actualMPBumpBaseMass)⁻¹ • (L.comp T) at X
  have hT : ‖T‖≤ρ⁻¹ := by
    unfold T
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ρ0)]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (inv_nonneg.mpr ρ0.le)).trans_eq (mul_one _)
  rw [X,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _≤(ρ^3*actualMPBumpBaseMass)⁻¹*(‖L‖*‖T‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le L T) (by positivity)
    _≤(ρ^3*actualMPBumpBaseMass)⁻¹*(A*ρ⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (B _) hT (norm_nonneg _) A0.le) (by positivity)
    _=_ := by field_simp [ρ0.ne',m.ne']

#print axioms actual_MP_bump_base_mass_positive
#print axioms actual_MP_bump_unit_mass
#print axioms actual_MP_bump_derivative_off_closed_ball
#print axioms actual_MP_bump_derivative_uniform_scale
end
end EMClassification.Tod3.Recovery

