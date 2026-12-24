import TOD2_FORWARD_MP_ACTUAL_ORTHOGONAL_CENTER_RELABELING_PRESERVES_RAW_METRIC_AND_F_M1
import TOD2_FORWARD_MP_ACTUAL_SELECTED_ORIGINAL_CHART_SUPPLIES_OWN_SMOOTH_CLOCK_M1

/-! Genuine four-coordinate linear action: the original clock stays
fixed and the entire spatial coordinate is acted on by the same
orthogonal transformation as all pole labels. -/
namespace EMClassification.MPCenters
open Set Function Topology ConverseGlue Tod3.Recovery
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualRelabelSpaceTime (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) : E→L[ℝ]E :=
  (axisRead 0).smulRight (eAxis 0)+actualSphereHomotopySpatialInclusion.comp
    (A.toContinuousLinearEquiv.toContinuousLinearMap.comp actualSingleCoulombSpatialProjection)

theorem mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (x:E) :
    let f:=mpActualRelabelSpaceTime A
    (f x) 0=x 0 ∧ actualSingleCoulombSpatialProjection (f x)=A (actualSingleCoulombSpatialProjection x) ∧
      MPspace (f x)=mpActualOrthogonalSpatialRelabeling A (MPspace x) := by
  intro f
  have sp:actualSingleCoulombSpatialProjection (f x)=A (actualSingleCoulombSpatialProjection x):=by
    change actualSingleCoulombSpatialProjection (x 0 • eAxis 0+actualSphereHomotopySpatialInclusion (A (actualSingleCoulombSpatialProjection x)))=_
    rw [map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
  refine ⟨?_,sp,congrArg (fun z:SpaceModel=>WithLp.ofLp z) sp⟩
  change x 0*(1:ℝ)+0=x 0
  ring

theorem mp_actual_orthogonal_spacetime_changes_are_mutual_inverses
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (z:E) :
    mpActualRelabelSpaceTime A.symm (mpActualRelabelSpaceTime A z)=z := by
  let w:=mpActualRelabelSpaceTime A z
  have read:=mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A z
  change w 0 • eAxis 0+actualSphereHomotopySpatialInclusion (A.symm (actualSingleCoulombSpatialProjection w))=z
  rw [read.1,read.2.1,A.symm_apply_apply]
  ext i
  fin_cases i
  · change z 0*(1:ℝ)+0=z 0;ring
  · change z 0*(0:ℝ)+z 1=z 1;ring
  · change z 0*(0:ℝ)+z 2=z 2;ring
  · change z 0*(0:ℝ)+z 3=z 3;ring

theorem mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images
    (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (z:E) :
    mpActualRelabelSpaceTime A z∈MPregion (P.mpActualOrthogonallyRelabeledConfiguration A) ↔ z∈MPregion P := by
  let R:=mpActualOrthogonalSpatialRelabeling A
  let w:=mpActualRelabelSpaceTime A z
  have spatial:MPspace w=R (MPspace z):=(mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A z).2.2
  change (∀i,MPspace w≠R (P.center i)) ↔ ∀i,MPspace z≠P.center i
  rw [spatial]
  exact forall_congr' (fun i=>R.injective.ne_iff)
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space
#print axioms EMClassification.MPCenters.mp_actual_orthogonal_spacetime_changes_are_mutual_inverses
#print axioms EMClassification.MPCenters.mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images
