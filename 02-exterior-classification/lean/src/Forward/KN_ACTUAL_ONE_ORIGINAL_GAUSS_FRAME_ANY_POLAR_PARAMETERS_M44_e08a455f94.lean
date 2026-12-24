import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40

/-! Remove every polar-germ hypothesis from first-field erasure and
the true single-field Einstein--Maxwell equations on the rotating
chart. This is also the source for the lapse gradient's Killing row. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
      ∀x∈Ω,A x=0 ∧ readRealTwo A x=0 ∧ EinsteinMaxwellAt G (readRealTwo B) x := by
  intro U D w W G A B Ω₀ measured x hx
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P b safe s sgn measured
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  obtain ⟨phys,dual,_,sk,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws (fun z _=>wt z) wc x hx un
  obtain ⟨J,K,X,a,j,p,m,gj,jo,j0,jS,jn,np,nm,mp,mass,iv,cv,zero⟩:=measured x hx
  have cost:=actual_same_paired_defect_zero_erases_original_fields _ zero
  have e0:actualPairElectricWritten (readRealTwo A) x J=0:=cost.2.1
  have b0:actualPairMagneticWritten G (readRealTwo A) x J s=0:=cost.2.2.1
  have erase:readRealTwo A x=0:=by
    apply actual_recovery_first_zero_from_original_normal_fields (G x) (readRealTwo A x) J s sgn phys.1.1 jo gj (fun i j=>congrArg Complex.re (sk i j))
    · intro i
      have e:=congrFun e0 i
      exact neg_eq_zero.mp e
    · intro i
      have e:=congrFun b0 i
      exact neg_eq_zero.mp e
  have full:=actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero G A x dual erase
  refine ⟨full,erase,?_,phys.1.2.2.2.2⟩
  intro i j
  have z:emStress G (readRealTwo A) x i j=0:=by simp [emStress,erase]
  have e:ricci G x i j=2*(emStress G (readRealTwo A) x i j+emStress G (readRealTwo B) x i j):=phys.1.2.1 i j
  rw [z,zero_add] at e
  exact e

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration
