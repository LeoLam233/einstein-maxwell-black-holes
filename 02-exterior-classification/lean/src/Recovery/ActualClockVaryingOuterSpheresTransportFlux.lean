import integration_tod3.RecoveryActualOriginalAngularCylinderSeamForStokes
import integration_tod3.RecoveryActualOriginalOuterSphereFixesOrientation

/-! An original end sphere in a spacetime chart typically has a NONCONSTANT
clock. Interpolate both that clock and the normalized developing point;
the exact four-dimensional Stokes calculation uses the actual angular
pullback with its original outward sign. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

def actualRecoveryClockVaryingMPHomotopy (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel) (z : E) : E :=
  let x := actualSingleCoulombSpatialProjection z
  (z 0*τ x) • eAxis 0+actualSphereHomotopySpatialInclusion (x+z 0 • (W x-x))

theorem actual_recovery_registered_angular_cylinder_true_clock_and_space (r θ φ s : ℝ) :
    let z := actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s)
    z 0=s ∧ actualSingleCoulombSpatialProjection z=r • angularDirection θ φ := by
  dsimp only
  rw [actual_recovery_angular_cylinder_true_position]
  constructor
  · change s*(1:ℝ)+0=s
    ring
  · rw [map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]

theorem actual_recovery_clock_varying_MP_tube_true_position
    (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel) (r θ φ s : ℝ) :
    let q := r • angularDirection θ φ
    actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s))=
      (s*τ q) • eAxis 0+actualSphereHomotopySpatialInclusion (q+s • (W q-q)) := by
  intro q
  obtain ⟨clk,sp⟩ := actual_recovery_registered_angular_cylinder_true_clock_and_space r θ φ s
  unfold actualRecoveryClockVaryingMPHomotopy
  rw [clk,sp]

theorem actual_recovery_clock_varying_MP_is_smooth_over_sphere
    (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel) (r : ℝ)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ)) :
    ∀ z,ContDiffAt ℝ ∞ (actualRecoveryClockVaryingMPHomotopy τ W) (actualRecoveryAngularCylinderMap r z) := by
  intro z
  let p := actualRecoveryAngularCylinderMap r z
  have read : actualSingleCoulombSpatialProjection p=r • angularDirection (z 1) (z 2) := by
    change actualSingleCoulombSpatialProjection (z 3 • eAxis 0+
      actualSphereHomotopySpatialInclusion (0+r • angularDirection (z 1) (z 2)))=_
    rw [map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
  have ts : ContDiffAt ℝ ∞ τ (actualSingleCoulombSpatialProjection p) := read.symm ▸ T (z 1) (z 2)
  have ws : ContDiffAt ℝ ∞ W (actualSingleCoulombSpatialProjection p) := read.symm ▸ S (z 1) (z 2)
  let c : E→ℝ := fun y=>y 0
  have C : ContDiffAt ℝ ∞ c p := (axisRead 0).contDiff.contDiffAt
  have D : ContDiffAt ℝ ∞ actualSingleCoulombSpatialProjection p := actualSingleCoulombSpatialProjection.contDiff.contDiffAt
  exact ((C.mul (ts.comp p D)).smul_const (eAxis 0)).add
    (actualSphereHomotopySpatialInclusion.contDiff.contDiffAt.comp p (D.add (C.smul ((ws.comp p D).sub D))))

theorem actual_recovery_clock_varying_tube_never_hits_any_MP_center
    {I : Type*} (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (near : ∀ θ : C30RDevelopedSphere,‖W (r • θ.val)-r • θ.val‖≤M)
    (far : ∀ i,M+‖P i‖<r) (θ φ : ℝ) (s : unitInterval) :
    actualSingleCoulombSpatialProjection (actualRecoveryClockVaryingMPHomotopy τ W
      (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s)))∉range P := by
  rw [actual_recovery_clock_varying_MP_tube_true_position,map_add,map_smul,
    (mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
    mp_actual_angular_spatial_coordinate_projection_is_original]
  let n : C30RDevelopedSphere := ⟨angularDirection θ φ,by rw [mem_sphere,dist_zero_right]; exact original_actual_angular_direction_is_unit θ φ⟩
  exact actual_recovery_original_outer_sphere_chord_never_hits_centers P r M r0 m0
    (fun k=>W (r • k.val)) near far s n

theorem actual_recovery_clock_varying_tube_stays_in_same_radial_shell
    (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel) (r M : ℝ) (r0 : 0<r)
    (near : ∀ θ : C30RDevelopedSphere,‖W (r • θ.val)-r • θ.val‖≤M)
    (θ φ : ℝ) (s : unitInterval) :
    let f := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
    ‖actualSingleCoulombSpatialProjection (f (actualAngularParameters θ φ s))‖∈Icc (r-M) (r+M) := by
  dsimp only [Function.comp_apply]
  rw [actual_recovery_clock_varying_MP_tube_true_position,map_add,map_smul,
    (mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
    mp_actual_angular_spatial_coordinate_projection_is_original]
  let n : C30RDevelopedSphere := ⟨angularDirection θ φ,by rw [mem_sphere,dist_zero_right]; exact original_actual_angular_direction_is_unit θ φ⟩
  let x := r • n.val
  let v := (s:ℝ) • (W x-x)
  have small : ‖v‖≤M := by
    change ‖(s:ℝ) • (W x-x)‖≤M
    rw [norm_smul,Real.norm_of_nonneg s.property.1]
    exact (mul_le_mul s.property.2 (near n) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have eq : ‖x‖=r := actual_recovery_normalized_outer_sphere_radius r r0 n
  have lo := norm_sub_le (x+v) v
  rw [add_sub_cancel_right,eq] at lo
  have up := norm_add_le x v
  rw [eq] at up
  change r-M≤‖x+v‖ ∧ ‖x+v‖≤r+M
  constructor <;> linarith only [small,lo,up]

theorem actual_recovery_original_clock_and_development_closed_two_flux
    {I : Type*} (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ))
    (near : ∀ θ : C30RDevelopedSphere,‖W (r • θ.val)-r • θ.val‖≤M)
    (far : ∀ i,M+‖P i‖<r)
    (B : Cov2) (Bs : ∀ i j,ContDiff ℝ ∞ (fun z=>B z i j)) (alt : ∀ z,(B z).transpose= -B z)
    (cl : ∀ z,actualSingleCoulombSpatialProjection z∉range P→
      ‖actualSingleCoulombSpatialProjection z‖∈Icc (r-M) (r+M)→∀i j k,exteriorDerivative B z i j k=0) :
    let f := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 1) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 0) 1 2) := by
  apply actual_recovery_angular_cylinder_stokes_for_actual_smooth_worldtube r _ 
    (actual_recovery_clock_varying_MP_is_smooth_over_sphere τ W r T S) B Bs alt 0 1 zero_le_one
  intro θ _ φ _ s hs
  exact cl _ (actual_recovery_clock_varying_tube_never_hits_any_MP_center P τ W r M r0 m0 near far θ φ ⟨s,hs⟩)
    (actual_recovery_clock_varying_tube_stays_in_same_radial_shell τ W r M r0 near θ φ ⟨s,hs⟩)

#print axioms actual_recovery_clock_varying_MP_tube_true_position
#print axioms actual_recovery_clock_varying_MP_is_smooth_over_sphere
#print axioms actual_recovery_clock_varying_tube_never_hits_any_MP_center
#print axioms actual_recovery_original_clock_and_development_closed_two_flux
end
end EMClassification.Tod3.Recovery
