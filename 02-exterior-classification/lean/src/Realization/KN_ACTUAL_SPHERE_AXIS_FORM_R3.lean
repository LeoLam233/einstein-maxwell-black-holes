import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The polar azimuthal form used in §9 is the restriction of
the true Cartesian sphere form x dy - y dx, so it extends
across both poles; this is distinct from treating dφ itself as
a smooth chart form. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def originalSpherePoint (θ φ:ℝ) : Fin 3→ℝ :=
  ![Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ]
def originalSphereVelocity (θ φ dθ dφ:ℝ) : Fin 3→ℝ :=
  ![Real.cos θ*Real.cos φ*dθ-Real.sin θ*Real.sin φ*dφ,
    Real.cos θ*Real.sin φ*dθ+Real.sin θ*Real.cos φ*dφ,-Real.sin θ*dθ]
def smoothAzimuthSphereForm (n v:Fin 3→ℝ) : ℝ := n 0*v 1-n 1*v 0

theorem kn_actual_sphere_velocity_derivative
    (θ φ dθ dφ:ℝ) (i:Fin 3) :
    HasDerivAt (fun t:ℝ=>originalSpherePoint (θ+t*dθ) (φ+t*dφ) i) (originalSphereVelocity θ φ dθ dφ i) 0 := by
  have c (x v:ℝ) : HasDerivAt (fun t:ℝ=>x+t*v) v 0 := by
    simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const v).const_add x)
  have ds (x v:ℝ) : HasDerivAt (fun t:ℝ=>Real.sin (x+t*v)) (Real.cos x*v) 0 := by
    have q : HasDerivAt Real.sin (Real.cos x) (x+0*v) := by simpa only [zero_mul,add_zero] using Real.hasDerivAt_sin x
    exact q.comp 0 (c x v)
  have dc (x v:ℝ) : HasDerivAt (fun t:ℝ=>Real.cos (x+t*v)) (-Real.sin x*v) 0 := by
    have q : HasDerivAt Real.cos (-Real.sin x) (x+0*v) := by simpa only [zero_mul,add_zero] using Real.hasDerivAt_cos x
    exact q.comp 0 (c x v)
  have Sθ := ds θ dθ
  have Cθ := dc θ dθ
  have Sφ := ds φ dφ
  have Cφ := dc φ dφ
  fin_cases i
  · have h := Sθ.mul Cφ
    apply h.congr_deriv
    simp [originalSphereVelocity]
    ring
  · have h := Sθ.mul Sφ
    apply h.congr_deriv
    simp [originalSphereVelocity]
    ring
  · simpa [originalSpherePoint,originalSphereVelocity] using Cθ

theorem kn_actual_axis_azimuth_is_sphere_polynomial_form (θ φ dθ dφ:ℝ) :
    smoothAzimuthSphereForm (originalSpherePoint θ φ) (originalSphereVelocity θ φ dθ dφ)=
      (Real.sin θ)^2*dφ := by
  simp [smoothAzimuthSphereForm,originalSpherePoint,originalSphereVelocity]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (Real.sin θ)^2*dφ*h

theorem kn_actual_axis_sphere_metric_is_cartesian
    (θ φ dθ dφ:ℝ) :
    (originalSphereVelocity θ φ dθ dφ 0)^2+(originalSphereVelocity θ φ dθ dφ 1)^2+
      (originalSphereVelocity θ φ dθ dφ 2)^2=dθ^2+(Real.sin θ)^2*dφ^2 := by
  simp [originalSphereVelocity]
  have a := Real.sin_sq_add_cos_sq θ
  have b := Real.sin_sq_add_cos_sq φ
  linear_combination dθ^2*a + ((Real.cos θ)^2*dθ^2+(Real.sin θ)^2*dφ^2)*b

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_sphere_velocity_derivative
#print axioms EMClassification.KNConverse.kn_actual_axis_azimuth_is_sphere_polynomial_form
#print axioms EMClassification.KNConverse.kn_actual_axis_sphere_metric_is_cartesian
