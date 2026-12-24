import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_Q_CARTESIAN_CLOCK_MAP_R4

/-! Positive collar overlap has genuinely nonsingular real
Cartesian Jacobian, using actual sphere orthogonality and the
same radial clock transformation. -/
namespace EMClassification.MPCenters
open Set Function Filter Matrix KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_kn_positive_latitude_column_is_tangent_to_its_true_sphere
    (q φ a b:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    spatialDot (knActualPositiveLatSphere q φ) (knActualPositiveLatVelocity q φ a b)=0 := by
  let R:=knActualPositiveLatRadius q
  have R0:R≠0:=(kn_original_positive_latitude_radius_and_unit q φ Q).1.ne'
  have H:=Real.sin_sq_add_cos_sq φ
  unfold spatialDot
  rw [Fin.sum_univ_three]
  change (R*Real.cos φ)*((-q/R)*Real.cos φ*a-R*Real.sin φ*b)+
    (R*Real.sin φ)*((-q/R)*Real.sin φ*a+R*Real.cos φ*b)+(-q)*(-a)=0
  field_simp [R0]
  linear_combination -q*a*H

theorem mp_actual_positive_Q_cartesian_linear_derivative_injective
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E) (R:0<axisRead 1 z)
    (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    Injective (fderiv ℝ (P.mpActualPositiveQCartesianMap i ε) z) := by
  let J:=fderiv ℝ (P.mpActualPositiveQCartesianMap i ε) z
  let r:=axisRead 1 z
  let n:=(mpActualSignedQPoint z).2
  let S:=1-(axisRead 2 z)^2
  have S0 : 0<S := by
    unfold S
    rw [←(kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).2.1]
    exact sq_pos_of_pos (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).1
  have K (u:E) (Ju:J u=0) : u=0 := by
    have H := P.mp_actual_positive_Q_written_cartesian_has_exact_shift_columns i ε z u R Q
    change J u=_ at H
    rw [Ju] at H
    let w:=mpActualSignedQColumn z u
    let v:=P.mpActualPhysicalSingularClockShiftVelocity i ε r n w
    have EV : actualMPAssembleCartesian v=0 := H.symm
    have t : v.1=0 := by
      rw [←(actual_mp_assemble_cartesian_reads_both_true_coordinates v).1,EV,map_zero]
    have b : v.2=0 := by
      rw [←(actual_mp_assemble_cartesian_reads_both_true_coordinates v).2,EV,map_zero]
    have Nu : spatialDot n w.2=0:=mp_actual_kn_positive_latitude_column_is_tangent_to_its_true_sphere _ _ _ _ Q
    have N : spatialDot n n=1:=(kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).2.2
    have ds := mp_actual_signed_spatial_blowup_on_true_tangent r n w w N Nu Nu
    change spatialDot v.2 v.2=w.1.2*w.1.2+r^2*spatialDot w.2 w.2 at ds
    rw [b] at ds
    have Z : spatialDot (0:Spatial) 0=0:=by simp [spatialDot]
    rw [Z] at ds
    have dot : spatialDot w.2 w.2=
        (axisRead 2 u)^2/S+S*(axisRead 3 u)^2 := by
      unfold spatialDot
      rw [Fin.sum_univ_three]
      simpa only [w,mpActualSignedQColumn,S,pow_two,mul_assoc] using (kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair
        (axisRead 2 z) (axisRead 3 z) (axisRead 2 u) (axisRead 2 u) (axisRead 3 u) (axisRead 3 u) Q).2
    rw [dot] at ds
    change 0=axisRead 1 u*axisRead 1 u+r^2*((axisRead 2 u)^2/S+S*(axisRead 3 u)^2) at ds
    have g₂ : 0≤(axisRead 2 u)^2/S:=div_nonneg (sq_nonneg _) S0.le
    have g₃ : 0≤S*(axisRead 3 u)^2:=mul_nonneg S0.le (sq_nonneg _)
    have r2 : 0<r^2:=sq_pos_of_pos R
    have u1 : axisRead 1 u=0:=by
      by_contra A
      have H := add_pos_of_pos_of_nonneg (mul_self_pos.mpr A) (mul_nonneg r2.le (add_nonneg g₂ g₃))
      exact H.ne' ds.symm
    have u2 : axisRead 2 u=0:=by
      by_contra A
      have H := add_pos_of_nonneg_of_pos (mul_self_nonneg (axisRead 1 u))
        (mul_pos r2 (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero A) S0) g₃))
      exact H.ne' ds.symm
    have u3 : axisRead 3 u=0:=by
      by_contra A
      have H := add_pos_of_nonneg_of_pos (mul_self_nonneg (axisRead 1 u))
        (mul_pos r2 (add_pos_of_nonneg_of_pos g₂ (mul_pos S0 (sq_pos_of_ne_zero A))))
      exact H.ne' ds.symm
    change axisRead 0 u-ε*(P.mass i/r+P.actualMPRegularBase i)^2*axisRead 1 u=0 at t
    have u0:axisRead 0 u=0:=by simpa only [u1,mul_zero,sub_zero] using t
    apply PiLp.ext
    intro a
    fin_cases a
    · exact u0
    · exact u1
    · exact u2
    · exact u3
  intro u v UV
  have Z:J (u-v)=0:=by rw [map_sub,UV,sub_self]
  exact sub_eq_zero.mp (K (u-v) Z)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_kn_positive_latitude_column_is_tangent_to_its_true_sphere
#print axioms EMClassification.MPCenters.mp_actual_positive_Q_cartesian_linear_derivative_injective
