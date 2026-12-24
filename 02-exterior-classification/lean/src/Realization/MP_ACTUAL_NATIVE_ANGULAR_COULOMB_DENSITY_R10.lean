import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import TOD2_REALIZATION_MP_ACTUAL_SMOOTH_LOCAL_REPRESENTATIVE_OF_ONE_POLE_R6
import integration_tod3.RecoveryActualGreenSphericalFace

/-! The same Cartesian Hodge tensor's two genuine angular columns
read minus the radial derivative and the positively oriented area. -/
namespace EMClassification.MPCenters
open Set Filter Function Tod3.Recovery Tod3.ChartCovariance Tod4 Tod4.LeviTable ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel

theorem mp_actual_angular_spatial_coordinate_projection_is_original
    (x:SpaceModel) : actualSingleCoulombSpatialProjection (actualSphereHomotopySpatialInclusion x)=x := by
  ext i
  fin_cases i <;> rfl

theorem mp_actual_spatial_Hodge_matrix_reads_cross_on_two_true_physical_columns
    (k:Fin 3→ℝ) (z:E) (u v:SpaceModel) :
    chartB (fun _=>mpStaticFluxNativeDual k) z
      (actualSphereHomotopySpatialInclusion u) (actualSphereHomotopySpatialInclusion v)=
        -(k 0*(u 1*v 2-u 2*v 1)+k 1*(u 2*v 0-u 0*v 2)+k 2*(u 0*v 1-u 1*v 0)) := by
  have U (v:SpaceModel) : (actualSphereHomotopySpatialInclusion v) 0=0∧
      (actualSphereHomotopySpatialInclusion v) 1=v 0∧
      (actualSphereHomotopySpatialInclusion v) 2=v 1∧
      (actualSphereHomotopySpatialInclusion v) 3=v 2:=⟨rfl,rfl,rfl,rfl⟩
  let K : FourMatrix := !![0,0,0,0;0,0,-k 2,k 1;0,k 2,0,-k 0;0,-k 1,k 0,0]
  have M : mpStaticFluxNativeDual k=K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K,mpStaticFluxNativeDual, Fin.sum_univ_three,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,
        eps1203,eps1302,eps2103,eps2301,eps3102,eps3201]
  rw [chartB_eval]
  simp only [M,Fin.sum_univ_four,(U u).1,(U u).2.1,(U u).2.2.1,(U u).2.2.2,
    (U v).1,(U v).2.1,(U v).2.2.1,(U v).2.2.2]
  simp [K]
  ring

theorem mp_actual_angular_coordinate_pull_two_rows_in_true_columns
    (B:Cov2) (f:E→E) (F:ContDiff ℝ ∞ f) (z:E) (i j:Ix4):
    actualCoordinatePull f B z i j=
      chartB B (f z) (fderiv ℝ f z (eAxis i)) (fderiv ℝ f z (eAxis j)) := by
  let L:=fderiv ℝ f z
  have J:actualChartJacobian f z=fluxTransferMatrix L:=by
    ext i j
    rw [actual_axis_jacobian f z (F.differentiable (by simp) z) i j,fluxTransferMatrix_apply]
  unfold actualCoordinatePull
  rw [J,fluxTransferMatrix_pair]

theorem mp_actual_angular_azimuth_seam_and_poles_cancel
    (B:Cov2) (b:ℝ→SpaceModel) (r:ℝ→ℝ) (Bs:ContDiff ℝ ∞ b) (Rs:ContDiff ℝ ∞ r) :
    let f:=actualSphereHomotopyWrittenMap b r
    (∀φ s,actualCoordinatePull f B (actualAngularParameters Real.pi φ s) 2 3=
      actualCoordinatePull f B (actualAngularParameters 0 φ s) 2 3)∧
    ∀θ s,actualCoordinatePull f B (actualAngularParameters θ (2*Real.pi) s) 3 1=
      actualCoordinatePull f B (actualAngularParameters θ 0 s) 3 1 := by
  intro f
  have F:=original_actual_angular_homotopy_is_smooth b r Bs Rs
  have P (φ:ℝ) : actualAngularPhiColumn Real.pi φ=0∧actualAngularPhiColumn 0 φ=0:=by
    constructor <;> ext i <;> fin_cases i <;> simp [actualAngularPhiColumn]
  have Z : ∀θ,angularDirection θ (2*Real.pi)=angularDirection θ 0 ∧
      actualAngularThetaColumn θ (2*Real.pi)=actualAngularThetaColumn θ 0:=by
    intro θ
    constructor <;> ext i <;> fin_cases i <;>
      simp [angularDirection,actualAngularThetaColumn,Real.sin_two_pi,Real.cos_two_pi]
  constructor
  · intro φ s
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs Real.pi φ s).2.1,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs 0 φ s).2.1,
      (P φ).1,(P φ).2]
    simp
  · intro θ s
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs θ (2*Real.pi) s).1,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs θ 0 s).1,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs θ (2*Real.pi) s).2.2,
      (original_actual_angular_homotopy_three_true_columns b r Bs Rs θ 0 s).2.2,
      (Z θ).1,(Z θ).2]
    have Fv : f (actualAngularParameters θ (2*Real.pi) s)=f (actualAngularParameters θ 0 s):=by
      change actualSphereHomotopySpatialInclusion (b s+r s • angularDirection θ (2*Real.pi))=
        actualSphereHomotopySpatialInclusion (b s+r s • angularDirection θ 0)
      rw [(Z θ).1]
    change chartB B (f (actualAngularParameters θ (2*Real.pi) s)) _ _=
      chartB B (f (actualAngularParameters θ 0 s)) _ _
    rw [Fv]

theorem mp_actual_angular_potential_pulled_two_has_original_signed_radial_density
    (u:SpaceModel→ℝ) (b:ℝ→SpaceModel) (r:ℝ→ℝ) (Bs:ContDiff ℝ ∞ b) (Rs:ContDiff ℝ ∞ r)
    (θ φ s:ℝ) :
    let n:=angularDirection θ φ
    let x:=b s+r s • n
    actualCoordinatePull (actualSphereHomotopyWrittenMap b r) (actualSpatialPotentialFluxTwo u)
      (actualAngularParameters θ φ s) 1 2=
      -(r s)^2*Real.sin θ*fderiv ℝ u x n := by
  intro n x
  have F:=original_actual_angular_homotopy_is_smooth b r Bs Rs
  have C:=original_actual_angular_homotopy_three_true_columns b r Bs Rs θ φ s
  rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,C.1,C.2.1]
  change chartB (fun _=>mpStaticFluxNativeDual (fun i=>normCutSpatialPartial u
    (actualSingleCoulombSpatialProjection (actualSphereHomotopySpatialInclusion x)) i))
    (actualSphereHomotopySpatialInclusion x) (actualSphereHomotopySpatialInclusion (r s • actualAngularThetaColumn θ φ))
      (actualSphereHomotopySpatialInclusion (r s • actualAngularPhiColumn θ φ)) = _
  rw [mp_actual_angular_spatial_coordinate_projection_is_original,
    mp_actual_spatial_Hodge_matrix_reads_cross_on_two_true_physical_columns,
    ←actual_MP_cartesian_radial_derivative u x n,Fin.sum_univ_three]
  have Cross:=original_actual_angular_cross_is_signed_outward_sphere_area θ φ
  have crossPrice (i j:Ix3) :
      (r s • actualAngularThetaColumn θ φ) i*(r s • actualAngularPhiColumn θ φ) j-
      (r s • actualAngularThetaColumn θ φ) j*(r s • actualAngularPhiColumn θ φ) i =
      (r s)^2*(actualAngularThetaColumn θ φ i*actualAngularPhiColumn θ φ j-
        actualAngularThetaColumn θ φ j*actualAngularPhiColumn θ φ i):=by
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring
  rw [crossPrice,crossPrice,crossPrice,Cross.1,Cross.2.1,Cross.2.2]
  ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_angular_spatial_coordinate_projection_is_original
#print axioms EMClassification.MPCenters.mp_actual_spatial_Hodge_matrix_reads_cross_on_two_true_physical_columns
#print axioms EMClassification.MPCenters.mp_actual_angular_azimuth_seam_and_poles_cancel
#print axioms EMClassification.MPCenters.mp_actual_angular_potential_pulled_two_has_original_signed_radial_density
