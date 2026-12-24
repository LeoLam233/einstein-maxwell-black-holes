import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Test the actual planar twist one-form against the C30R radial
multiplier. The angular component is the derivative of the same
physical circle curve, not a different flux datum. -/
namespace EMClassification
open Set MeasureTheory
open scoped Real ENNReal Topology
noncomputable section
set_option maxRecDepth 3850
set_option maxHeartbeats 2400000

def normPhysicalCircle (r θ : ℝ) : NormPlane :=
  (r*Real.cos θ,r*Real.sin θ)

def normPhysicalCircleVelocity (r θ : ℝ) : NormPlane :=
  (-r*Real.sin θ,r*Real.cos θ)

def normPlanarTwistRadial (W : ℝ→ℝ) (x : NormPlane) : NormPlane :=
  (W (normOriginalPlanarRadius x)/(normOriginalPlanarRadius x)^2) • x

def normPlanarTwistJT (x : NormPlane) : NormPlane := (x.2,-x.1)

theorem norm_actual_circle_parametric_velocity (r θ : ℝ) :
    HasDerivAt (normPhysicalCircle r) (normPhysicalCircleVelocity r θ) θ := by
  unfold normPhysicalCircle normPhysicalCircleVelocity
  simpa only [mul_neg,neg_mul] using
    ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)

theorem norm_actual_circle_radius_read (r θ : ℝ) (hp : 0≤r) :
    normOriginalPlanarRadius (normPhysicalCircle r θ)=r := by
  unfold normOriginalPlanarRadius normPhysicalCircle
  dsimp only
  rw [show (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 by
      linear_combination r^2*Real.sin_sq_add_cos_sq θ,
    Real.sqrt_sq hp]

theorem norm_actual_polar_twist_flux_pointwise
    (W : ℝ→ℝ) (Ω : NormPlane→NormPlane) (r θ : ℝ) (hr : 0<r) :
    r*normDot (normPlanarTwistRadial W (normPhysicalCircle r θ))
      (normPlanarTwistJT (Ω (normPhysicalCircle r θ)))=
      (W r/r)*normDot (normPhysicalCircleVelocity r θ) (Ω (normPhysicalCircle r θ)) := by
  unfold normPlanarTwistRadial
  rw [norm_actual_circle_radius_read r θ hr.le]
  let o := Ω (normPhysicalCircle r θ)
  change r*((W r/r^2*(r*Real.cos θ))*o.2+(W r/r^2*(r*Real.sin θ))*(-o.1))=
    (W r/r)*((-r*Real.sin θ)*o.1+(r*Real.cos θ)*o.2)
  field_simp [hr.ne']; ring

theorem norm_actual_polar_twist_flux_exact
    (W : ℝ→ℝ) (Ω : NormPlane→NormPlane) :
    (∫ x,normDot (normPlanarTwistRadial W x) (normPlanarTwistJT (Ω x)))=
      ∫ p in polarCoord.target,(W p.1/p.1)*
        normDot (normPhysicalCircleVelocity p.1 p.2) (Ω (normPhysicalCircle p.1 p.2)) := by
  rw [←integral_comp_polarCoord_symm]
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have R : 0<p.1 := hp.1
  change p.1*normDot (normPlanarTwistRadial W (normPhysicalCircle p.1 p.2))
    (normPlanarTwistJT (Ω (normPhysicalCircle p.1 p.2)))=_
  exact norm_actual_polar_twist_flux_pointwise W Ω p.1 p.2 R

end
end EMClassification
#print axioms EMClassification.norm_actual_circle_parametric_velocity
#print axioms EMClassification.norm_actual_polar_twist_flux_exact
