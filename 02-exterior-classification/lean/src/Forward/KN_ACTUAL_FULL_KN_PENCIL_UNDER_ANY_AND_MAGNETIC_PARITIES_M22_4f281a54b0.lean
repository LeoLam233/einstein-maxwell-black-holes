import TOD2_REALIZATION_KN_ACTUAL_NATIVE_DYONIC_POLAR_FLUX_BOTH_CHARGES_R4_M1

/-! The diagonal sign at the end need not be a rotational symmetry of
the charged spinning spacetime. Under (u,v,w), spin reads as uv*a and
the magnetic field picks up uvw. This proves the signed angular flux
by the original polar integral, even for a flipped spin axis. -/
namespace EMClassification.KNConverse
open Set Function MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200

def knActualSignedSpatialVector (u v w:ℝ) (x:Spatial):Spatial:=![u*x 0,v*x 1,w*x 2]

def knActualSignedBLVelocity (u v w:ℝ) (x:KNModelVelocity):KNModelVelocity:=(x.1,knActualSignedSpatialVector u v w x.2)

theorem kn_actual_signed_axis_frame_preserves_full_electric_weight_and_reverses_magnetic_volume_by_its_actual_sign
    (u v w:ℝ) (hu:u=1∨u= -1) (hv:v=1∨v= -1) (hw:w=1∨w= -1)
    (a r qe qm:ℝ) (n:Spatial) (x y:KNModelVelocity) :
    knNativeDyonicPencil a r qe qm (knActualSignedSpatialVector u v w n)
      (knActualSignedBLVelocity u v w x) (knActualSignedBLVelocity u v w y)=
    knNativeDyonicPencil (u*v*a) r qe (u*v*w*qm) n x y := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  all_goals
    simp [knActualSignedBLVelocity,knActualSignedSpatialVector,knNativeDyonicPencil,knNativeElectricPencil,
      knNativeMagneticPencil,knNativeElectricWeightDerivative,knNativeMagneticWeightDerivative,
      knActualVelocityEta,knNativeEtaExteriorDerivative,knNativeSphereArea,kn_same_native_wedge_true_evaluation,
      knActualVelocityTime,knActualVelocityRadius,knActualVelocitySphere,knActualVelocityAzimuth,knNativeSigma,smul_eq_mul]
    <;> ring

theorem kn_actual_signed_Cartesian_sphere_full_true_polar_pencil_integrates_to_exactly_the_oriented_magnetic_charge
    (u v w:ℝ) (hu:u=1∨u= -1) (hv:v=1∨v= -1) (hw:w=1∨w= -1)
    (a r qe qm:ℝ) (r0:0<r) :
    let f:=fun θ φ:ℝ=>knNativeDyonicPencil a r qe qm (knActualSignedSpatialVector u v w (originalSpherePoint θ φ))
      (knActualSignedBLVelocity u v w ((0,0),originalSphereVelocity θ φ 1 0))
      (knActualSignedBLVelocity u v w ((0,0),originalSphereVelocity θ φ 0 1))
    (4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,f θ φ)=u*v*w*qm := by
  intro f
  have eq:f=knActualNativeDyonicPolarDensity (u*v*a) r qe (u*v*w*qm):=by
    funext θ φ
    change knNativeDyonicPencil _ _ _ _ _ _ _=_
    rw [kn_actual_signed_axis_frame_preserves_full_electric_weight_and_reverses_magnetic_volume_by_its_actual_sign u v w hu hv hw]
    simp [knActualNativeDyonicPolarDensity,knActualNativeUnitPolarFluxDensity,knNativeDyonicPencil,smul_eq_mul]
  rw [eq]
  exact kn_actual_same_native_dyonic_polar_density_flux _ _ _ _ r0

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_axis_frame_preserves_full_electric_weight_and_reverses_magnetic_volume_by_its_actual_sign
#print axioms EMClassification.KNConverse.kn_actual_signed_Cartesian_sphere_full_true_polar_pencil_integrates_to_exactly_the_oriented_magnetic_charge
