import TOD2_REALIZATION_MP_ACTUAL_MASS_MONOPOLE_FALLOFF_R3
import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_FIELDS_R6
import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4
import CLASSIFICATION_TARGET_G_R2

/-! In the very same Cartesian coordinates the physical MP lapse
and conformal metric read the original mass monopole. The estimate
is uniform over all actual far directions and original times. -/
namespace EMClassification.MPCenters
open Set Filter Function Matrix
open scoped BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1460000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_harmonic_quadratic_mass_price_for_both_metric_blocks
    (r m C H:ℝ) (r₀:1≤r) (m₀:0≤m) (C₀:0≤C) (H₁:1≤H)
    (A:|H-(1+m/r)|≤C/r^2) :
    |H^2-(1+2*m/r)|≤(2*C+3*(m+C)^2)/r^2∧
    |(-(H^2)⁻¹)-(-1+2*m/r)|≤(2*C+3*(m+C)^2)/r^2 := by
  have rpos:0<r:=zero_lt_one.trans_le r₀
  have H0:0<H:=zero_lt_one.trans_le H₁
  have eH : |H-1|≤(m+C)/r:=by
    have Q:=abs_add_le (H-(1+m/r)) (m/r)
    have e : C/r^2≤C/r:=div_le_div_of_nonneg_left C₀ rpos (by nlinarith only [mul_nonneg rpos.le (sub_nonneg.mpr r₀)])
    rw [abs_of_nonneg (div_nonneg m₀ rpos.le)] at Q
    rw [show H-1=(H-(1+m/r))+m/r by ring,add_div]
    exact Q.trans (by linarith only [A,e])
  have EE : (H-1)^2≤(m+C)^2/r^2:=by
    rw [←div_pow,←sq_abs (H-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) eH _
  have B : 0≤(2*H+1)/H^2:=div_nonneg (by positivity) (sq_nonneg _)
  have Bd : (2*H+1)/H^2≤3:=by
    apply (div_le_iff₀ (pow_pos H0 _)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr H₁) (show 0≤3*H+1 by linarith only [H₁])]
  have a : |2*(H-(1+m/r))|≤2*(C/r^2):=by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left A (by norm_num)
  constructor
  · rw [show H^2-(1+2*m/r)=2*(H-(1+m/r))+(H-1)^2 by ring]
    calc
      _≤|2*(H-(1+m/r))|+|(H-1)^2|:=abs_add_le _ _
      _≤2*(C/r^2)+3*((m+C)^2/r^2):=by
        rw [abs_of_nonneg (sq_nonneg (H-1))]
        exact add_le_add a (EE.trans (le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)))
      _=_:=by ring
  · rw [show -(H^2)⁻¹-(-1+2*m/r)=2*(H-(1+m/r))-(H-1)^2*((2*H+1)/H^2) by
      field_simp [H0.ne'];ring]
    calc
      _≤|2*(H-(1+m/r))|+|(H-1)^2*((2*H+1)/H^2)|:=abs_sub _ _
      _≤2*(C/r^2)+3*((m+C)^2/r^2):=by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) B),mul_comm 3]
        exact add_le_add a (mul_le_mul EE Bd B (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      _=_:=by ring

theorem mp_actual_native_metric_reads_full_rest_monopole_far
    (P:MPCenters k) :
    ∃R>0,∃C≥0,∀x:E,R<‖spatialOf x‖→∀i j:Ix4,
      |P.actualMPFullNativeMetric x i j-decayMonopole (∑a:Fin k,P.mass a) x i j|≤C/‖spatialOf x‖^2 := by
  let m:=∑a:Fin k,P.mass a
  let d:=fun i:Fin k=>mpActualCenterPrice (P.center i)
  let B:=2*∑i:Fin k,P.mass i*d i
  let R:=1+∑i:Fin k,2*d i
  have m0 : 0≤m:=Finset.sum_nonneg (fun i _=>(P.mass_pos i).le)
  have d0 (i:Fin k):0≤d i:=norm_MP_actual_center_price_nonnegative (P.center i)
  have B0:0≤B:=mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>mul_nonneg (P.mass_pos i).le (d0 i)))
  have R1:1≤R:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>mul_nonneg (by norm_num) (d0 i)))
  refine ⟨R,zero_lt_one.trans_le R1,2*B+3*(m+B)^2,add_nonneg (mul_nonneg (by norm_num) B0) (mul_nonneg (by norm_num) (sq_nonneg _)),?_⟩
  intro x X i j
  let r:=‖spatialOf x‖
  let y:=normMPNativeSpatialProjection x
  have Rr : mpActualAmbientRadius 0 y=r:=by
    have T:=KNConverse.kn_actual_native_direction_dot_from_euclidean_sphere_norm (spatialOf x)
    change spatialDot y y=r^2 at T
    rw [mpActualAmbientRadius,sub_zero,T,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have rr : 1≤r:=R1.trans X.le
  have wide (i:Fin k):max 1 (2*d i)≤mpActualAmbientRadius 0 y:=by
    rw [Rr]
    have L:=Finset.single_le_sum (f:=fun i:Fin k=>2*d i)
      (fun j _=>mul_nonneg (by norm_num) (d0 j)) (Finset.mem_univ i)
    exact max_le rr (by dsimp only [R] at X;linarith only [L,X])
  have h := P.actualMP_mass_monopole_uniform_error y wide (Rr.symm ▸ rr)
  rw [Rr] at h
  have h0 : 1≤P.actualMPFullNativeH x:=by
    change 1≤P.actualMPAmbientH y
    unfold actualMPAmbientH
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>div_nonneg (P.mass_pos i).le (Real.sqrt_nonneg _)))
  have S := mp_actual_harmonic_quadratic_mass_price_for_both_metric_blocks r m B
    (P.actualMPFullNativeH x) rr m0 B0 h0 h
  by_cases Eq:i=j
  · subst j
    refine Fin.cases ?_ (fun i=>?_) i
    · simpa [actualMPFullNativeMetric,mpStaticNativeMetric,decayMonopole,eta,r] using S.2
    · simpa [actualMPFullNativeMetric,mpStaticNativeMetric,decayMonopole,eta,r] using S.1
  · rw [show P.actualMPFullNativeMetric x i j=0 from Matrix.diagonal_apply_ne _ Eq]
    have t : decayMonopole m x i j=0:=by simp [decayMonopole,eta,Eq]
    rw [t,sub_zero,abs_zero]
    exact div_nonneg (by positivity) (sq_nonneg _)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_harmonic_quadratic_mass_price_for_both_metric_blocks
#print axioms EMClassification.MPCenters.mp_actual_native_metric_reads_full_rest_monopole_far
