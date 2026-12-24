import TOD2_NORM_ACTUAL_POLAR_TWIST_FLUX_R4
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the true signed circle estimates on their actual
polar branch. The Jacobian is r, cancelling the leftover
1/r in the multiplier and giving the same unweighted
physical two-dimensional Dirichlet energy. -/
namespace EMClassification
open Set MeasureTheory
open scoped Real ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2200000

theorem norm_actual_polar_jacobian_integrable (f : NormPlane→ℝ)
    (h : Integrable f) :
    IntegrableOn (fun p:NormPlane=>p.1*f (normPhysicalCircle p.1 p.2)) polarCoord.target := by
  have H := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ:=(volume:Measure NormPlane)) polarCoord.open_target.measurableSet
    (fun p _=>(hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn f).mp h.integrableOn
  refine H.congr ((ae_restrict_iff' polarCoord.open_target.measurableSet).2
    (Filter.Eventually.of_forall fun p hp=>?_ ))
  change |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p)=_
  rw [det_fderivPolarCoordSymm,abs_of_pos hp.1]
  rfl

theorem norm_actual_polar_circulation_controls_weighted_twist
    (W : ℝ→ℝ) (Ω : NormPlane→NormPlane) (E₀ : NormPlane→ℝ) (K : ℝ)
    (hK : 0≤K) (w : ∀r>0,0≤W r ∧ W r≤1) (ep : ∀x,0≤E₀ x)
    (hE : Integrable E₀)
    (hV : Integrable (fun x=>normDot (normPlanarTwistRadial W x) (normPlanarTwistJT (Ω x))))
    (circle : ∀r>0,
      |∫θ in Ioo (-Real.pi) Real.pi,
        normDot (normPhysicalCircleVelocity r θ) (Ω (normPhysicalCircle r θ))|≤
          K*r^2*(∫θ in Ioo (-Real.pi) Real.pi,E₀ (normPhysicalCircle r θ))) :
    |∫x,normDot (normPlanarTwistRadial W x) (normPlanarTwistJT (Ω x))| ≤ K*(∫x,E₀ x) := by
  let μ := (volume:Measure ℝ).restrict (Ioi (0:ℝ))
  let ν := (volume:Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)
  let F := fun p : NormPlane=> (W p.1/p.1)*
    normDot (normPhysicalCircleVelocity p.1 p.2) (Ω (normPhysicalCircle p.1 p.2))
  let G := fun p : NormPlane=> p.1*E₀ (normPhysicalCircle p.1 p.2)
  have pm : μ.prod ν=(volume:Measure NormPlane).restrict polarCoord.target :=
    Measure.prod_restrict (Ioi (0:ℝ)) (Ioo (-Real.pi) Real.pi)
  have JF : Integrable F (μ.prod ν) := by
    rw [pm]
    refine (norm_actual_polar_jacobian_integrable _ hV).congr
      ((ae_restrict_iff' polarCoord.open_target.measurableSet).2
        (Filter.Eventually.of_forall fun p hp=>?_ ))
    exact norm_actual_polar_twist_flux_pointwise W Ω p.1 p.2 hp.1
  have JG : Integrable G (μ.prod ν) := by
    rw [pm]
    exact norm_actual_polar_jacobian_integrable _ hE
  let A := fun r=>∫θ,F (r,θ) ∂ν
  let B := fun r=>∫θ,G (r,θ) ∂ν
  have allA : Integrable A μ := JF.integral_prod_left
  have allB : Integrable B μ := JG.integral_prod_left
  have price (r : ℝ) (hr : 0<r) : |A r|≤K*B r := by
    let Q := ∫θ,E₀ (normPhysicalCircle r θ) ∂ν
    have nQ : 0≤Q := integral_nonneg (fun θ=>ep _)
    have idA : A r=(W r/r)*(∫θ,
        normDot (normPhysicalCircleVelocity r θ) (Ω (normPhysicalCircle r θ)) ∂ν) :=
      integral_const_mul (W r/r) (fun θ=>normDot (normPhysicalCircleVelocity r θ) (Ω (normPhysicalCircle r θ)))
    have idB : B r=r*Q := integral_const_mul r (fun θ=>E₀ (normPhysicalCircle r θ))
    have wR : 0≤W r/r := div_nonneg (w r hr).1 hr.le
    rw [idA,abs_mul,abs_of_nonneg wR,idB]
    calc
      _≤(W r/r)*(K*r^2*Q) := mul_le_mul_of_nonneg_left (circle r hr) wR
      _=W r*(K*(r*Q)) := by field_simp [hr.ne']
      _≤1*(K*(r*Q)) := mul_le_mul_of_nonneg_right (w r hr).2 (by positivity)
      _=_ := one_mul _
  have P : (∫r,|A r| ∂μ)≤∫r,K*B r ∂μ := by
    apply integral_mono_ae allA.abs (allB.const_mul K)
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall price)
  have S : (∫r,A r ∂μ)=∫x,normDot (normPlanarTwistRadial W x) (normPlanarTwistJT (Ω x)) := by
    rw [norm_actual_polar_twist_flux_exact]
    change (∫r,A r ∂μ)=∫p,F p ∂((volume:Measure NormPlane).restrict polarCoord.target)
    rw [←pm]
    exact (integral_prod F JF).symm
  have Y : (∫r,B r ∂μ)=∫x,E₀ x := by
    calc
      _=∫p,G p ∂(μ.prod ν) := (integral_prod G JG).symm
      _=∫x,E₀ x := by
        rw [pm]
        exact integral_comp_polarCoord_symm E₀
  have T : |∫r,A r ∂μ|≤∫r,|A r| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm A (μ:=μ))
  rw [integral_const_mul,Y] at P
  rw [←S]
  exact T.trans P

end
end EMClassification
#print axioms EMClassification.norm_actual_polar_jacobian_integrable
#print axioms EMClassification.norm_actual_polar_circulation_controls_weighted_twist

