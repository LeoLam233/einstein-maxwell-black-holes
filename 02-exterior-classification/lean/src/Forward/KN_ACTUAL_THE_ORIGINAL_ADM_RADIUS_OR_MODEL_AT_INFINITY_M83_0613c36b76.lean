import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_STATIONARY_METRIC_MIXED_ROW_ITSELF_IS_THE_EXPLICIT_UNSCALED_CARTESIAN_ROTATION_COVECTOR_ON_THE_WHOLE_ORIGINAL_MASS_SHELL_M80
import integration_tod3.RecoveryActualConformalKillingCovector
import integration_tod3.RecoveryActualSignedAxialMaxwellThroughChart
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry SpatialChartCovariance
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem kn_actual_the_measured_developed_Logarithm_has_the_literal_radial_derivative_on_the_whole_unscaled_Euclidean_shell_from_the_actual_distance_identity_not_an_electric_coordinate_assumption
    (u:SpaceModel→ℝ) (c y:SpaceModel) (μ:ℝ) (mp:0<μ) (ud:DifferentiableAt ℝ u y)
    (rad:∀ᶠ z in 𝓝 y,dist z c=μ*Real.exp (u z)):
    actualRecoveryLogDifferentialAxis u y=(dist y c^2)⁻¹ • (y-c).ofLp:=by
  let π:Ix3→(SpaceModel→L[ℝ]ℝ):=fun i=>PiLp.proj 2 (fun _:Ix3=>ℝ) i
  let R:=knActualOriginalUnscaledRadiusSquared c
  have d(j:Ix3):HasFDerivAt (fun z:SpaceModel=>z j-c j) (π j) y:=(π j).hasFDerivAt.sub_const _
  have dQ:=(((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2)
  have dj(i:Ix3):fderiv ℝ R y (endUnitAxis i)=2*(y i-c i):=by
    rw [show fderiv ℝ R y=_ from dQ.fderiv]
    fin_cases i <;> simp [π,endUnitAxis,smul_eq_mul]
  let f:=fun z:SpaceModel=>Real.exp (2*u z)
  have sf:∀z:SpaceModel,f z=Real.exp (u z)^2:=by
    intro z
    change Real.exp (2*u z)=_
    rw [show (2:ℝ)*u z=u z+u z by ring,Real.exp_add,pow_two]
  have eq:R=ᶠ[𝓝 y](fun z=>μ^2*f z):=rad.mono fun z hz=>by
    change R z=μ^2*f z
    rw [show R z=dist z c^2 from kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center c z,hz,mul_pow,sf]
  have scale:μ^2*f y=dist y c^2:=by rw [sf,rad.self_of_nhds,mul_pow]
  have pos:0<dist y c:=rad.self_of_nhds.symm ▸ mul_pos mp (Real.exp_pos _)
  funext i
  have dd:=actual_written_partial_mul (fun _:SpaceModel=>μ^2) f y i (differentiableAt_const _) ((ud.const_mul (2:ℝ)).exp)
  have df:=actual_recovery_conformal_exp2_original_partial u y ud i
  change normCutSpatialPartial f y i=2*f y*actualRecoveryLogDifferentialAxis u y i at df
  have dc:normCutSpatialPartial (fun _:SpaceModel=>μ^2) y i=0:=by simp [normCutSpatialPartial]
  rw [dc,zero_mul,zero_add,df] at dd
  have dr:fderiv ℝ (fun z=>μ^2*f z) y (endUnitAxis i)=2*(y i-c i):=by rw [←eq.fderiv_eq,dj]
  change fderiv ℝ (fun z=>μ^2*f z) y (endUnitAxis i)=_ at dd
  rw [dr] at dd
  change actualRecoveryLogDifferentialAxis u y i=(dist y c^2)⁻¹*(y i-c i)
  apply mul_left_cancel₀ (show dist y c^2≠0 from pow_ne_zero _ pos.ne')
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 pos.ne'),one_mul,←scale]
  linarith only [dd]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_measured_developed_Logarithm_has_the_literal_radial_derivative_on_the_whole_unscaled_Euclidean_shell_from_the_actual_distance_identity_not_an_electric_coordinate_assumption
