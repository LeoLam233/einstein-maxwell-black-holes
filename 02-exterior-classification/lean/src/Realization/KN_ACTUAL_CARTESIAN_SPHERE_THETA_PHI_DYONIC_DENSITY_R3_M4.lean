
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_DYONIC_POLAR_FLUX_BOTH_CHARGES_R4_M1
import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6

/-! Evaluate the exact same written Faraday tensor on the two literal
polar velocities of the original marked Cartesian sphere. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_Cartesian_sphere_reads_dyonic_polar_density
    (P:Parameters) (Qe Qm R θ φ:ℝ) (R₀:0<R) (h:outer P-P.M<R) :
    let L:=actualSphereHomotopySpatialInclusion
    let y:=L (R • angularDirection θ φ)
    let v:=L (R • actualAngularThetaColumn θ φ)
    let w:=L (R • actualAngularPhiColumn θ φ)
    chartB (knActualCartesianWrittenFaraday P Qe Qm) y v w=
      knActualNativeDyonicPolarDensity P.spin (R+P.M) Qe Qm θ φ := by
  intro L y v w
  have A (x:SpaceModel) : knActualCartesianSpatialCL (L x)=x:=
    (kn_actual_shifted_Cartesian_spatial_projection_is_published (L x)).trans (by
      ext i
      rfl)
  have t (x:SpaceModel) : axisRead 0 (L x)=0:=rfl
  let n:=originalSpherePoint θ φ
  let u:=originalSphereVelocity θ φ 1 0
  let b:=originalSphereVelocity θ φ 0 1
  have N : WithLp.ofLp (angularDirection θ φ)=n:=rfl
  have U : WithLp.ofLp (actualAngularThetaColumn θ φ)=u:=by
    funext i
    fin_cases i <;> simp [actualAngularThetaColumn,u,originalSphereVelocity]
  have V : WithLp.ofLp (actualAngularPhiColumn θ φ)=b:=by
    funext i
    fin_cases i <;> simp [actualAngularPhiColumn,b,originalSphereVelocity]
  have du:spatialDot n u=0:=by
    unfold n u spatialDot originalSpherePoint originalSphereVelocity
    simp [Fin.sum_univ_three,-Real.sin_sq_add_cos_sq]
    linear_combination (Real.sin θ*Real.cos θ)*(Real.sin_sq_add_cos_sq φ)
  have db:spatialDot n b=0:=by
    unfold n b spatialDot originalSpherePoint originalSphereVelocity
    simp [Fin.sum_univ_three,-Real.sin_sq_add_cos_sq]
    ring
  have nR:‖knActualCartesianSpatialCL y‖=R:=by
    rw [show knActualCartesianSpatialCL y=R • angularDirection θ φ from A _,
      norm_smul,Real.norm_eq_abs,abs_of_pos R₀,original_actual_angular_direction_is_unit,mul_one]
  have Yn : WithLp.ofLp (originalActualEuclideanDirection (knActualCartesianSpatialCL y))=n:=by
    change WithLp.ofLp (‖knActualCartesianSpatialCL y‖⁻¹ • knActualCartesianSpatialCL y)=n
    rw [nR,show knActualCartesianSpatialCL y=R • angularDirection θ φ from A _,smul_smul,
      inv_mul_cancel₀ R₀.ne',one_smul,N]
  have span (x:SpaceModel) (w₀:Spatial) (Hx:WithLp.ofLp x=w₀) (D:spatialDot n w₀=0) :
      knActualShiftedCartesianBLSlots R⁻¹ n (axisRead 0 (L (R • x)))
        (WithLp.ofLp (knActualCartesianSpatialCL (L (R • x))))=((0,0),w₀) := by
    have C : WithLp.ofLp (knActualCartesianSpatialCL (L (R • x)))=(fun i=>R*w₀ i):=by
      rw [A,Hx.symm]
      rfl
    have D₀:spatialDot n (fun i=>R*w₀ i)=0:=by
      change (∑i:Ix3,n i*(R*w₀ i))=0
      calc
        _=R*∑i:Ix3,n i*w₀ i:=by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _=>by ring)
        _=0:=by rw [←show spatialDot n w₀=∑i:Ix3,n i*w₀ i from rfl,D,mul_zero]
    rw [C,t]
    unfold knActualShiftedCartesianBLSlots
    rw [D₀]
    apply congrArg (fun k:Spatial=>((0,0),k))
    funext i
    simp only [zero_mul,sub_zero]
    rw [←mul_assoc,inv_mul_cancel₀ R₀.ne',one_mul]
  let z:knActualShiftedFourCartesianOpen P:=⟨y,by change outer P-P.M<‖knActualCartesianSpatialCL y‖; rw [nR]; exact h⟩
  have A₀:=kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P Qe Qm z v w
  have B₀:=kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows P Qe Qm z v w
  have C₀:chartB (knActualCartesianWrittenFaraday P Qe Qm) y v w=
      knActualCartesianFaradayNativeRows P Qe Qm y v w:=A₀.symm.trans B₀
  rw [C₀]
  unfold knActualCartesianFaradayNativeRows
  dsimp only
  rw [nR,Yn,show v=L (R • actualAngularThetaColumn θ φ) from rfl,
    show w=L (R • actualAngularPhiColumn θ φ) from rfl,span _ _ U du,span _ _ V db]
  unfold knActualNativeDyonicPolarDensity knActualNativeUnitPolarFluxDensity knNativeDyonicPencil
  simp only [ite_eq_right Bool.false_ne_true,_root_.add_apply,_root_.smul_apply,smul_eq_mul,u,b,n]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_Cartesian_sphere_reads_dyonic_polar_density
