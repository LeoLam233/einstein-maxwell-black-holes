import TOD4_SCHAUDER_NEWTON_ACTUAL_POLAR_POLE_R7
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact C30R cylindrical polar geometry of the same Euclidean
Cartesian end: x=exp(ρ)ω pulls Euclidean volume to exp(3ρ)dρ dΩ.
This is first proved for nonnegative functions so it can compare
the actual physical measures directly, without a priori integrability. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

def actualSpinPolarLog (z : GraphUnitSphere×ℝ) : SpaceModel :=
  Real.exp z.2 • z.1.val

theorem actual_spinPolarLog_radius (z : GraphUnitSphere×ℝ) :
    ‖actualSpinPolarLog z‖=Real.exp z.2 := by
  have h : ‖z.1.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using z.1.property
  unfold actualSpinPolarLog
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),h,mul_one]

theorem actual_spinPolarLog_measurable : Measurable actualSpinPolarLog :=
  (Real.continuous_exp.measurable.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst)

theorem actual_spin_polar_lintegral_three (f : SpaceModel→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ x,f x)=∫⁻ a : GraphUnitSphere,
      (∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • a.val)) ∂(volume : Measure SpaceModel).toSphere := by
  let μ : Measure SpaceModel := volume
  let H := homeomorphUnitSphereProd SpaceModel
  let F : GraphUnitSphere×GraphPositiveRay→ℝ≥0∞ := fun z=>f (z.2.val • z.1.val)
  let ext := ({0}ᶜ : Set SpaceModel)
  have hMeas : MeasurableSet ext := (measurableSet_singleton _).compl
  have hD : Module.finrank ℝ SpaceModel = 3 := finrank_euclideanSpace_fin
  have he : F ∘ H = f ∘ (Subtype.val : ext→SpaceModel) := by
    funext x
    have h : (H.symm (H x)).val=(H x).2.val • (H x).1.val := rfl
    rw [H.symm_apply_apply] at h
    exact congrArg f h.symm
  have hMP : MeasurePreserving H (μ.comap (Subtype.val : ext→SpaceModel))
      (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hD] at h
    exact h
  have hF : Measurable F :=
    mf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have h₁ : (∫⁻ x,f x ∂μ)=∫⁻ x : ext,(F ∘ H) x ∂μ.comap Subtype.val := by
    rw [he]
    change (∫⁻ x,f x ∂μ)=∫⁻ x : ext,f x.val ∂μ.comap Subtype.val
    rw [lintegral_subtype_comap hMeas f]
    exact (restrict_compl_singleton (μ:=μ) 0).symm ▸ rfl
  have h₂ : (∫⁻ x : ext,(F ∘ H) x ∂μ.comap Subtype.val)=
      ∫⁻ p,F p ∂μ.toSphere.prod (Measure.volumeIoiPow 2) := by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
    rfl
  have hRay (a : GraphUnitSphere) :
      (∫⁻ r : GraphPositiveRay,f (r.val • a.val) ∂Measure.volumeIoiPow 2) =
        ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • a.val) := by
    have p : Measurable (fun r : GraphPositiveRay=>ENNReal.ofReal (r.val^2)) :=
      (measurable_subtype_coe.pow_const _).ennreal_ofReal
    unfold Measure.volumeIoiPow
    change (∫⁻ r : GraphPositiveRay,f (r.val • a.val) ∂
      (Measure.comap Subtype.val volume).withDensity (fun r=>ENNReal.ofReal (r.val^2)))=_
    have qm : Measurable (fun r : GraphPositiveRay=>f (r.val • a.val)) :=
      mf.comp ((measurable_subtype_coe : Measurable (Subtype.val : GraphPositiveRay→ℝ)).smul
        (measurable_const : Measurable (fun _ : GraphPositiveRay=>a.val)))
    rw [lintegral_withDensity_eq_lintegral_mul _ p qm]
    exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ=>ENNReal.ofReal (r^2)*f (r • a.val))
  calc
    _=∫⁻ x : ext,(F ∘ H) x ∂μ.comap Subtype.val := h₁
    _=∫⁻ p,F p ∂μ.toSphere.prod (Measure.volumeIoiPow 2) := h₂
    _=∫⁻ a : GraphUnitSphere, (∫⁻ r : GraphPositiveRay,f (r.val • a.val) ∂Measure.volumeIoiPow 2)
      ∂μ.toSphere := lintegral_prod _ hF.aemeasurable
    _=_ := lintegral_congr hRay

theorem actual_spin_polar_log_lintegral_three (f : SpaceModel→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ x,f x)=∫⁻ z : GraphUnitSphere×ℝ,ENNReal.ofReal ((Real.exp z.2)^3)*
      f (actualSpinPolarLog z) ∂((volume : Measure SpaceModel).toSphere.prod volume) := by
  rw [actual_spin_polar_lintegral_three f mf]
  have h : Measurable (fun z : GraphUnitSphere×ℝ=>ENNReal.ofReal ((Real.exp z.2)^3)*
      f (actualSpinPolarLog z)) :=
    ((Real.continuous_exp.measurable.comp measurable_snd).pow_const _).ennreal_ofReal.mul
      (mf.comp actual_spinPolarLog_measurable)
  rw [lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro a
  let g := fun r : ℝ=>ENNReal.ofReal (r^2)*f (r • a.val)
  have C := lintegral_image_eq_lintegral_abs_deriv_mul (f:=Real.exp) (s:=univ)
    MeasurableSet.univ (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ,Real.range_exp,Measure.restrict_univ] at C
  change (∫⁻ r in Ioi (0:ℝ),g r)=_
  rw [C]
  apply lintegral_congr
  intro t
  unfold g actualSpinPolarLog
  dsimp only
  rw [abs_of_pos (Real.exp_pos _),←mul_assoc,←ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [pow_succ (Real.exp t) 2,mul_comm ((Real.exp t)^2)]

#print axioms actual_spinPolarLog_radius
#print axioms actual_spinPolarLog_measurable
#print axioms actual_spin_polar_lintegral_three
#print axioms actual_spin_polar_log_lintegral_three
end
end EMClassification.Tod3.SpinEnd