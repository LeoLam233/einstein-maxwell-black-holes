import integration_tod3.RecoveryActualGreenSphericalFace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual stable trivialization of the tangent bundle of the
round unit two-sphere. The point is a member of the genuine
sphere, not a new abstractly trivial bundle. Its two-dimensional
orthogonal tangent, together with the normal line, has a single
global three-dimensional Euclidean frame. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRoundSphereNormalLinear (p : GraphUnitSphere) : SpaceModel→ₗ[ℝ]ℝ :=
  (innerSL ℝ p.val).toLinearMap

def actualRoundSphereTangent (p : GraphUnitSphere) : Submodule ℝ SpaceModel :=
  LinearMap.ker (actualRoundSphereNormalLinear p)

theorem actual_round_sphere_normal_reads_unit
    (p : GraphUnitSphere) : actualRoundSphereNormalLinear p p.val=1 := by
  change inner ℝ p.val p.val=1
  rw [real_inner_self_eq_norm_sq,actual_MP_sphere_ray_unit,one_pow]

def actualRoundSphereTangentProjection (p : GraphUnitSphere) (v : SpaceModel) :
    actualRoundSphereTangent p := ⟨v-(actualRoundSphereNormalLinear p v) • p.val,by
  change actualRoundSphereNormalLinear p (v-(actualRoundSphereNormalLinear p v) • p.val)=0
  rw [map_sub,map_smul,actual_round_sphere_normal_reads_unit,smul_eq_mul,mul_one,sub_self]⟩

def actualRoundSphereStableLinearEquiv (p : GraphUnitSphere) :
    SpaceModel≃ₗ[ℝ] ℝ×actualRoundSphereTangent p where
  toFun v := (actualRoundSphereNormalLinear p v,actualRoundSphereTangentProjection p v)
  invFun u := u.1 • p.val+u.2.val
  map_add' v w := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      change v+w-(actualRoundSphereNormalLinear p (v+w)) • p.val =
        (v-(actualRoundSphereNormalLinear p v) • p.val)+(w-(actualRoundSphereNormalLinear p w) • p.val)
      rw [map_add,add_smul]
      abel
  map_smul' a v := by
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      change a • v-(actualRoundSphereNormalLinear p (a • v)) • p.val =
        a • (v-(actualRoundSphereNormalLinear p v) • p.val)
      rw [map_smul,smul_sub,smul_smul,smul_eq_mul]
  left_inv v := by
    change (actualRoundSphereNormalLinear p v) • p.val + (v-(actualRoundSphereNormalLinear p v) • p.val)=v
    abel
  right_inv v := by
    have t : actualRoundSphereNormalLinear p v.2.val=0 := v.2.property
    have p' : actualRoundSphereNormalLinear p (v.1 • p.val+v.2.val)=v.1 := by
      rw [map_add,map_smul,actual_round_sphere_normal_reads_unit,t,smul_eq_mul,mul_one,add_zero]
    apply Prod.ext
    · exact p'
    · apply Subtype.ext
      change v.1 • p.val+v.2.val-(actualRoundSphereNormalLinear p (v.1 • p.val+v.2.val)) • p.val=v.2.val
      rw [p']
      abel

theorem actual_round_sphere_stable_equiv_preserves_real_pair
    (p : GraphUnitSphere) (u v : ℝ×actualRoundSphereTangent p) :
    inner ℝ ((actualRoundSphereStableLinearEquiv p).symm u)
      ((actualRoundSphereStableLinearEquiv p).symm v) =
      u.1*v.1+inner ℝ u.2.val v.2.val := by
  change inner ℝ (u.1 • p.val+u.2.val) (v.1 • p.val+v.2.val) = _
  have uv : inner ℝ p.val u.2.val=0 := u.2.property
  have vv : inner ℝ p.val v.2.val=0 := v.2.property
  have U : inner ℝ u.2.val p.val=0 := by rw [real_inner_comm,uv]
  have rho : inner ℝ p.val p.val=1 := actual_round_sphere_normal_reads_unit p
  simp only [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,rho,vv,U,
    mul_one,mul_zero,add_zero,zero_add,mul_comm v.1 u.1]

theorem actual_round_sphere_log_radial_frame_derivative
    (p : GraphUnitSphere) (ρ : ℝ) (u : ℝ×actualRoundSphereTangent p) :
    HasDerivAt (fun t : ℝ=>Real.exp (ρ+t*u.1) • (p.val+t • u.2.val))
      (Real.exp ρ • (actualRoundSphereStableLinearEquiv p).symm u) 0 := by
  have f : HasDerivAt (fun t : ℝ=>ρ+t*u.1) u.1 0 := by
    have H := (hasDerivAt_const (0:ℝ) ρ).add ((hasDerivAt_id (0:ℝ)).mul_const u.1)
    have E : (fun _ : ℝ=>ρ)+(fun t=>id t*u.1)=(fun t=>ρ+t*u.1) := rfl
    rwa [E,one_mul,zero_add] at H
  have g : HasDerivAt (fun t : ℝ=>p.val+t • u.2.val) u.2.val 0 := by
    have H := (hasDerivAt_const (0:ℝ) p.val).add ((hasDerivAt_id (0:ℝ)).smul_const u.2.val)
    have E : (fun _ : ℝ=>p.val)+(fun t=>id t • u.2.val)=(fun t=>p.val+t • u.2.val) := rfl
    rwa [E,one_smul,zero_add] at H
  have H := f.exp.smul g
  simp only [zero_mul,add_zero,zero_smul] at H
  change HasDerivAt _ (Real.exp ρ • (u.1 • p.val+u.2.val)) 0
  rw [smul_add,smul_smul,add_comm]
  exact H
#print axioms actual_round_sphere_normal_reads_unit
#print axioms actualRoundSphereStableLinearEquiv
#print axioms actual_round_sphere_stable_equiv_preserves_real_pair
#print axioms actual_round_sphere_log_radial_frame_derivative
end
end EMClassification.Tod3.Recovery

