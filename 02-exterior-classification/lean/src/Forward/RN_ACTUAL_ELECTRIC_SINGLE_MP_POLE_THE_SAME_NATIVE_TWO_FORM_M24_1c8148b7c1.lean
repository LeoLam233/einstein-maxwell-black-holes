import TOD2_FORWARD_RN_ACTUAL_ZERO_SPIN_ELECTRIC_KN_PENCIL_READS_THE_GEOMETRIC_RADIAL_WEDGE_M23
import TOD2_FORWARD_RN_ACTUAL_SINGLE_LABEL_TRANSLATION_IDENTIFIES_THE_ORIGINAL_WHOLE_PUNCTURED_REGIONS_M21

/-! The actual coordinate derivative of the unique Coulomb pole is
compared with the model's true KN electric 2-form, with no gauge
choice or inferred magnetic sign. -/
namespace EMClassification.MPCenters
open Set Function ConverseGlue KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel

theorem mp_actual_one_pole_Maxwell_is_exactly_electric_extreme_RN_on_the_entire_true_cartesian_exterior
    (P:MPCenters 1) (z:knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse) :
    P.actualMPFullNativeFaraday (z.val+P.mpActualSingleWrittenCenter)=
    knActualCartesianWrittenFaraday P.mpActualExtremeRN.toPhysicalConverse (P.mass 0) 0 z.val := by
  let x:=knActualCartesianSpatialCL z.val
  let R:=‖x‖
  let w:=z.val+P.mpActualSingleWrittenCenter
  let m:=P.mass 0
  let K:=P.mpActualExtremeRN.toPhysicalConverse
  let n:=WithLp.ofLp (originalActualEuclideanDirection x)
  have zw:w∈MPregion P:=(P.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior z.val).2 z.property
  let y:P.Exterior:=⟨MPspace w,zw⟩
  have d:y.val-P.center 0=WithLp.ofLp x:=P.mp_actual_single_pole_translation_exact_spatial_difference z.val
  have r0:0<R:=by
    apply norm_pos_iff.mpr
    intro x0
    apply zw 0
    apply sub_eq_zero.mp
    change y.val-P.center 0=0
    rw [d,x0]
    rfl
  have m0:0<m:=P.mass_pos 0
  have sum0:R+m≠0:=by positivity
  have rad:Real.sqrt (spatialDot (WithLp.ofLp x) (WithLp.ofLp x))=R:=by
    change _=‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [spatialDot,Real.norm_eq_abs,pow_two]
  have h:P.H y=1+m/R:=P.mp_actual_single_pole_centered_original_MP_harmonic_is_one_plus_mass_over_the_true_radius z.val
  have dh (V:Spatial):P.dH y V= -(m*spatialDot (WithLp.ofLp x) V/R^3):=by
    simp [dH,d,rad,m]
  have nd (V:Spatial):spatialDot n V=R⁻¹*spatialDot (WithLp.ofLp x) V:=by
    change (∑i:Ix3,(R⁻¹*x i)*V i)=R⁻¹*(∑i:Ix3,x i*V i)
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  let s:P.actualMPExteriorOpen:=⟨w,by
    change w∈(P.actualMPExteriorOpen:Set E)
    rw [←P.mp_actual_published_region_is_same_native_Cartesian_exterior]
    exact zw⟩
  ext i j
  let u:=eAxis i
  let v:=eAxis j
  have vv:=P.actual_mp_cartesian_original_Faraday_bilinear s u v
  rw [show chartB P.actualMPFullNativeFaraday s.val u v=P.actualMPFullNativeFaraday w i j from chartB_axes _ _ i j] at vv
  change P.actualMPFullNativeFaraday w i j=knActualCartesianFaradayNativeRows K m 0 z.val u v
  rw [vv,kn_actual_cartesian_electric_zero_spin_exact_measured_radial_wedge K rfl m z.val u v]
  change -(P.H y)^(-2:ℤ)*(P.dH y (MPspace u)*(axisRead 0 v)-P.dH y (MPspace v)*(axisRead 0 u))=
      m/(R+m)^2*(spatialDot n (MPspace u)*(axisRead 0 v)-spatialDot n (MPspace v)*(axisRead 0 u))
  rw [h,dh,dh,nd,nd]
  have frac:1+m/R=(R+m)/R:=by field_simp
  rw [frac]
  simp only [zpow_neg,zpow_ofNat]
  field_simp [r0.ne',sum0]
  all_goals ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_one_pole_Maxwell_is_exactly_electric_extreme_RN_on_the_entire_true_cartesian_exterior
