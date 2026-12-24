import TOD2_REALIZATION_MP_ACTUAL_NATIVE_GLOBAL_HYPERBOLICITY_R10
import TOD2_MP_TRUE_CAUSAL_COMPACT_SPEED_R5

/-! In the same original static MP field, a radial clock coefficient
strictly smaller than the actual H^2 pays both orientations:
the clock strictly increases on every future causal tangent,
and its exact graph has a positive definite induced metric. -/
namespace EMClassification.MPCenters
open Set Function
open scoped Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {k:ℕ}

theorem mp_actual_original_radial_cut_strictly_temporal_and_spacelike
    (P:MPCenters k) (x:P.Exterior) (τ slope:ℝ) (n:Spatial) (N:spatialDot n n=1)
    (L:|slope| < (P.H x)^2) :
    (∀(t:ℝ) (u:Spatial),P.metric (τ,x) (t,u) (t,u)≤0→
      P.metric (τ,x) (t,u) (1,0)<0→0<t+slope*spatialDot n u)∧
    (∀u:Spatial,u≠0→P.metric (τ,x) (-(slope*spatialDot n u),u) (-(slope*spatialDot n u),u)>0) := by
  let H:=P.H x
  have h0 : 0<H := by
    change 0<P.H x
    rw [←P.actualMPAmbientH_is_original_H x]
    exact P.actualMPAmbientH_pos x.val
  have h2:0<H^2:=sq_pos_of_pos h0
  have nNorm : normMPEuclidean n=1 := by unfold normMPEuclidean;rw [N,Real.sqrt_one]
  have dot (u:Spatial):|spatialDot n u|≤normMPEuclidean u := by
    simpa only [nNorm,one_mul] using norm_mp_physical_dot_abs_Cauchy n u
  have sq (t:ℝ) (u:Spatial) :
      H^2*P.metric (τ,x) (t,u) (t,u)=(H^2*normMPEuclidean u)^2-t^2 := by
    change H^2*(-H^(-2:ℤ)*t*t+H^2*spatialDot u u)=_
    rw [←norm_mp_norm_squares,zpow_neg]
    field_simp [h0.ne']
    ring
  constructor
  · intro t u T F
    have tc : 0<t := by
      have Z : P.metric (τ,x) (t,u) (1,0)= -((H^2)⁻¹)*t := by
        change -H^(-2:ℤ)*t*1+H^2*spatialDot u 0=_
        simp [zpow_neg,spatialDot]
      rw [Z] at F
      by_contra! B
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr h2.le)) B)) F
    have C := mul_nonpos_of_nonneg_of_nonpos h2.le T
    rw [sq] at C
    have CS : H^2*normMPEuclidean u≤t := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) tc.le
      linarith only [C]
    have v : |slope*spatialDot n u|<t := by
      rw [abs_mul]
      by_cases u0:u=0
      · have Z : spatialDot n u=0:= by simp [u0,spatialDot]
        rwa [Z,abs_zero,mul_zero]
      · have V : 0<normMPEuclidean u:=Real.sqrt_pos.mpr (norm_mp_spatial_dot_self_pos u u0)
        exact ((mul_le_mul_of_nonneg_left (dot u) (abs_nonneg slope)).trans_lt
          (mul_lt_mul_of_pos_right L V)).trans_le CS
    linarith only [(abs_lt.mp v).1]
  · intro u u0
    have V : 0<normMPEuclidean u:=Real.sqrt_pos.mpr (norm_mp_spatial_dot_self_pos u u0)
    have v : |slope*spatialDot n u|<H^2*normMPEuclidean u := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (dot u) (abs_nonneg slope)).trans_lt (mul_lt_mul_of_pos_right L V)
    have Q : 0<(H^2*normMPEuclidean u)^2-(-(slope*spatialDot n u))^2 := by
      have e := pow_lt_pow_left₀ v (abs_nonneg _) (by decide : (2:ℕ)≠0)
      rw [sq_abs] at e
      nlinarith only [e]
    have E := sq (-(slope*spatialDot n u)) u
    by_contra! B
    have S := mul_nonpos_of_nonneg_of_nonpos h2.le B
    rw [E] at S
    exact (not_lt_of_ge S) Q

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_radial_cut_strictly_temporal_and_spacelike
