import TOD2_REALIZATION_MP_ACTUAL_COMPACT_EXTERIOR_SLAB_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2

/-! A genuine normalized sphere curve realizes every actual
screen tangent without losing the exact radial clock or feeding
a non-unit ambient curve into the Coulomb factorization. -/
namespace EMClassification.MPCenters
open Set Function Filter KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def mpActualRenormalizedSphereLine (n w:Spatial) (t:ℝ) : Spatial :=
  (mpActualAmbientRadius 0 (n+t • w))⁻¹ • (n+t • w)

theorem mp_actual_sphere_line_has_true_screen_velocity_and_unit_germ
    (n w:Spatial) (N:spatialDot n n=1) (W:spatialDot n w=0) :
    mpActualRenormalizedSphereLine n w 0=n ∧
    HasDerivAt (mpActualRenormalizedSphereLine n w) w 0∧
    (∀ᶠ t in 𝓝 (0:ℝ),spatialDot (mpActualRenormalizedSphereLine n w t) (mpActualRenormalizedSphereLine n w t)=1) := by
  let l:=fun t:ℝ=>n+t • w
  have L:HasDerivAt l w 0 := by
    simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add n
  have l₀:l 0=n:=by simp [l]
  have B : mpActualAmbientRadius 0 n=1 := by
    unfold mpActualAmbientRadius
    rw [sub_zero,N,Real.sqrt_one]
  have n0 : n≠0 := by
    intro z
    simp [z,spatialDot] at N
  have Nl : ∀ᶠ t in 𝓝 (0:ℝ),l t≠0 := by
    have C := L.continuousAt
    have nz : l 0≠0:=l₀.symm ▸ n0
    exact C.eventually_ne nz
  have v : HasDerivAt (fun t=>(mpActualAmbientRadius 0 (l t))⁻¹) 0 0 := by
    have R := norm_MP_true_inverse_radius_hasDerivAt l 0 w 0 L (by rwa [l₀])
    apply R.congr_deriv
    rw [l₀,sub_zero,W,zero_div,neg_zero]
  have h : HasDerivAt (mpActualRenormalizedSphereLine n w) w 0 := by
    apply (v.smul L).congr_deriv
    rw [l₀,B]
    simp
  refine ⟨?_,h,?_⟩
  · simp only [mpActualRenormalizedSphereLine,zero_smul,add_zero,B,inv_one,one_smul]
  · filter_upwards [Nl] with t t0
    let r:=mpActualAmbientRadius 0 (l t)
    have rp : 0<r :=
      (norm_MP_actual_ambient_radius_smooth_away 0 (l t) t0).2
    have r2 : r^2=spatialDot (l t) (l t) := by
      unfold r mpActualAmbientRadius
      rw [sub_zero,Real.sq_sqrt]
      unfold spatialDot
      exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    change spatialDot (r⁻¹ • l t) (r⁻¹ • l t)=1
    unfold spatialDot at r2 ⊢
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _=(r⁻¹)^2*(∑i:Ix3,l t i*l t i) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
      _=1 := by rw [←r2];field_simp [rp.ne']

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_sphere_line_has_true_screen_velocity_and_unit_germ
