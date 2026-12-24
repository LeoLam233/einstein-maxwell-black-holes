import integration_tod3.RecoveryActualRoundOneOriginalEnd
import integration_tod3.RecoveryActualOuterAffineBound

namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem kn_actual_a_true_full_round_mass_shell_has_preconnected_small_lapse_sublevels_and_original_physical_representatives_below_every_threshold
    {B:Type*} [TopologicalSpace B] (Y:B→SpaceModel) (c:SpaceModel) (μ d:ℝ) (mp:0<μ) (dn:0≤d)
    (E:B≃ₜactualRecoveryRadialExterior c (μ*d)) (read:∀x,(E x).val=Y x)
    (p N:B→ℝ) (pp:∀x,0<p x) (np:∀x,0<N x) (sq:∀x,p x^2-N x^2=d^2)
    (distY:∀x,dist (Y x) c=μ*(p x+N x)) (n:ℝ) (npos:0<n):
    let s:=Real.sqrt (d^2+n^2)
    d<s ∧ (∀x,p x<s ↔ N x<n) ∧ IsPreconnected {x:B|p x<s} ∧ (∃x:B,p x<s):=by
  intro s
  have spos:0<s:=Real.sqrt_pos.mpr (by positivity)
  have s2:s^2=d^2+n^2:=Real.sq_sqrt (by positivity)
  have dlt:d<s:=(sq_lt_sq₀ dn spos.le).mp (by nlinarith only [s2,sq_pos_of_pos npos])
  have cmp (x:B): p x<s ↔ N x<n:=by
    rw [←sq_lt_sq₀ (pp x).le spos.le,←sq_lt_sq₀ (np x).le npos.le]
    constructor <;> intro h <;> linarith only [h,s2,sq x]
  have ann:{x:B|p x<s}={x:B|dist (Y x) c<μ*(s+n)}:=by
    ext x
    change p x<s ↔ dist (Y x) c<μ*(s+n)
    rw [distY,mul_lt_mul_iff_right₀ mp]
    constructor
    · intro px
      exact add_lt_add px ((cmp x).mp px)
    · intro h
      by_contra! ns
      have nn:n≤N x:=le_of_not_gt (fun v=>(not_lt_of_ge ns) ((cmp x).mpr v))
      exact (not_lt_of_ge (add_le_add ns nn)) h
  have conn:IsPreconnected {x:B|p x<s}:=by
    rw [ann]
    exact actual_round_lower_developed_annulus_preconnected Y c (μ*d) (μ*(s+n)) (mul_nonneg mp.le dn) E read
  let r:=μ*((d+s+n)/2)
  have small:r<μ*(s+n):=mul_lt_mul_of_pos_left (by linarith only [dlt,npos] : (d+s+n)/2<s+n) mp
  have large:μ*d<r:=mul_lt_mul_of_pos_left (by linarith only [dlt,npos] : d<(d+s+n)/2) mp
  let axis:GraphUnitSphere:=⟨endUnitAxis 0,by rw [mem_sphere,dist_zero_right,actual_recovery_end_axis_norm]⟩
  let y:=actualMPGreenSpherePoint c r axis
  have rad:dist y c=r:=(actual_MP_sphere_ray_dist c r axis).trans (abs_of_pos ((mul_nonneg mp.le dn).trans_lt large))
  let v:actualRecoveryRadialExterior c (μ*d):=⟨y,by change μ*d<dist y c;rwa [rad]⟩
  refine ⟨dlt,cmp,conn,E.symm v,?_⟩
  change E.symm v∈{x:B|p x<s}
  rw [ann]
  change dist (Y (E.symm v)) c<μ*(s+n)
  rw [←read,E.apply_symm_apply]
  change dist y c<μ*(s+n)
  rwa [rad]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_full_round_mass_shell_has_preconnected_small_lapse_sublevels_and_original_physical_representatives_below_every_threshold
