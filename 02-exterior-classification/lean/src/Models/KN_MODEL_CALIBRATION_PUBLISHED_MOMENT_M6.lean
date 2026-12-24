import TOD2_KN_MODEL_CALIBRATION_DERIVATIVE_M4
import TOD2_KN_MODEL_CALIBRATION_POSITIVE_NORMAL_M4
import TOD2_KN_MODEL_CALIBRATION_COMPACT_ANGULAR_LIMIT_M1

/- C30R §9.1 and the exact forward readout: the published signed physical
integral on Boyer--Lindquist time levels has limit M a, for every admissible
parameter, with no divisions by spin or charge and no strict-extremality assumption. -/
namespace EMClassification.KNParameters
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem actual_axial_cut_uses_same_compact_density (p : KNParameters) (r θ : ℝ)
    (hr : max p.outerRadius (2*p.mass)<r) (hθ : θ ∈ Icc 0 Real.pi) :
    p.KRadialAxial r θ*p.radialUnit r θ*p.orientedAreaDensity r θ =
      -p.calibrationCompactDensity r⁻¹ θ := by
  have hr₁ : p.outerRadius < r := (le_max_left _ _).trans_lt hr
  have rp : 0<r := (mul_pos (by norm_num : (0:ℝ)<2) p.mass_pos).trans ((le_max_right _ _).trans_lt hr)
  have s : 0<p.sigmaPolar r θ := add_pos_of_pos_of_nonneg (sq_pos_of_pos rp)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hD:=p.angularDenom_pos hr₁ θ
  obtain ⟨q,hp⟩:=actual_axial_model_positive_cut_density p r θ hr hθ
  have S : p.calibrationCompactSigma r⁻¹ θ = p.sigmaPolar r θ / r^2 := by
    unfold calibrationCompactSigma sigmaPolar
    field_simp [rp.ne']
  have D : p.calibrationCompactDenom r⁻¹ θ = p.angularDenom r θ/r^4 := by
    unfold calibrationCompactDenom angularDenom delta
    field_simp [rp.ne']; ring
  have d : p.calibrationCompactDeriv r⁻¹ θ = p.angularDenomRadialDerivative r θ/r^3 := by
    unfold calibrationCompactDeriv angularDenomRadialDerivative
    field_simp [rp.ne']
  have c : 2*p.mass-p.qsq*r⁻¹=(2*p.mass*r-p.qsq)/r := by
    field_simp [rp.ne']
  calc
    p.KRadialAxial r θ*p.radialUnit r θ*p.orientedAreaDensity r θ =
        (-p.angularPhiPhi r θ)*deriv (fun x=>p.axialShift x θ) r*
          ((p.angularDenom r θ/p.sigmaPolar r θ)*Real.sin θ)/2 := by
      unfold KRadialAxial
      rw [mul_assoc _ (p.radialUnit r θ) (p.orientedAreaDensity r θ),q]
      field_simp [hp.ne']
    _ = -p.calibrationCompactDensity r⁻¹ θ := by
      rw [actual_axialShift_radial_derivative p hr₁]
      unfold calibrationCompactDensity angularPhiPhi
      rw [S,D,d,c]
      field_simp [rp.ne',s.ne',hD.ne']

theorem actual_axial_cut_signed_integral_recovers_published_Ma (p : KNParameters) :
    p.CalibratesAngularMomentum := by
  have same : ∀ᶠ r : ℝ in atTop, p.modelAngularMomentumCut r=p.calibrationCompactMoment r⁻¹ := by
    filter_upwards [eventually_gt_atTop (max p.outerRadius (2*p.mass))] with r hr
    have h : (∫ θ in (0:ℝ)..Real.pi,
        p.KRadialAxial r θ*p.radialUnit r θ*p.orientedAreaDensity r θ) =
        ∫ θ in (0:ℝ)..Real.pi,-p.calibrationCompactDensity r⁻¹ θ := by
      apply intervalIntegral.integral_congr
      intro θ H
      exact actual_axial_cut_uses_same_compact_density p r θ hr
        (by simpa only [uIcc_of_le Real.pi_pos.le] using H)
    unfold modelAngularMomentumCut calibrationCompactMoment
    rw [h,intervalIntegral.integral_neg]
    field_simp [Real.pi_ne_zero]; ring
  have t : Tendsto (fun r : ℝ => p.calibrationCompactMoment r⁻¹) atTop
      (𝓝 (p.calibrationCompactMoment 0)) :=
    (calibration_compact_moment_continuous p).continuousAt.tendsto.comp tendsto_inv_atTop_zero
  rw [calibration_compact_moment_at_zero] at t
  exact t.congr' (same.mono (fun _ h=>h.symm))

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.actual_axial_cut_uses_same_compact_density
#print axioms EMClassification.KNParameters.actual_axial_cut_signed_integral_recovers_published_Ma
