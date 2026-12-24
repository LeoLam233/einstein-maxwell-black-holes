import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_FOUR_COORDINATES_R5
import integration_tod3.RestActualNativeSpacetimeTensorPull
open Set Filter Function Topology
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.RestHarmonic Tod3.StationaryRicci WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]

def actualWrittenABVelocity (κ:ℝ)(z w:SpaceTimeModel):SpaceTimeModel:=
  (axisRead 0 w/(κ*axisRead 0 z)) • eAxis 0 +
  (κ/2*(axisRead 1 z*axisRead 0 w+axisRead 0 z*axisRead 1 w)) • eAxis 1+
  (axisRead 2 w) • eAxis 2+(axisRead 3 w) • eAxis 3

theorem the_positive_quadrant_sends_all_four_real_tangent_columns_into_the_same_original_signed_Gaussian_source
    (κ:ℝ)(kk:κ≠0)(z:SpaceTimeModel)(az:0<axisRead 0 z)(w:SpaceTimeModel):
    fderiv ℝ (gncActualLogQuadrant κ) z w=actualWrittenABVelocity κ z w:=by
  let line:=fun t:ℝ=>z+t • w
  have l0:line 0=z:=by simp [line]
  have dl:HasDerivAt line w 0:=by simpa only [line,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have reg:=((gnc_actual_log_quadrant_smoothAt κ z az).differentiableAt (by decide))
  exact (reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl l0.symm).unique (gnc_actual_log_quadrant_direction_derivative κ kk z w az)

/-- Coordinate reading uses the derivative of the real Y at
(v,r,angular label). The same formula serves both the spacetime metric
and the skew Faraday form; it is not a flat auxiliary bilinear form. -/
theorem the_two_tensor_read_through_the_actual_positive_exponential_logchart_is_the_native_Gaussian_tensor_on_its_literal_velocity_columns
    (Y:SpaceTimeModel→M)(B:MetricField M)(κ:ℝ)(kk:κ≠0)(z:SpaceTimeModel)(az:0<axisRead 0 z)
    (ys:ContMDiffAt NativeSpaceTimeModel STModel ∞ Y (gncActualLogQuadrant κ z))(i j:Ix4):
    restMassActualNativeSpacetimeTensorPull (Y∘gncActualLogQuadrant κ) B z i j =
      chartB (restMassActualNativeSpacetimeTensorPull Y B) (gncActualLogQuadrant κ z)
        (actualWrittenABVelocity κ z (eAxis i)) (actualWrittenABVelocity κ z (eAxis j)):=by
  let L:=gncActualLogQuadrant κ;let x:=L z
  let J : SpaceTimeModel →L[ℝ] TVec (Y x) := mfderiv NativeSpaceTimeModel STModel Y x
  have lg : HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel L z (fderiv ℝ L z) :=
    ((gnc_actual_log_quadrant_smoothAt κ z az).differentiableAt (by decide)).hasFDerivAt.hasMFDerivAt
  have yg : HasMFDerivAt NativeSpaceTimeModel STModel Y (L z) J :=
    (ys.mdifferentiableAt (by decide)).hasMFDerivAt
  have chain : mfderiv NativeSpaceTimeModel STModel (Y ∘ L) z = J.comp (fderiv ℝ L z) :=
    (yg.comp z lg).mfderiv
  have pd(i:Ix4):mfderiv NativeSpaceTimeModel STModel (Y ∘ L) z (eAxis i)=
      mfderiv NativeSpaceTimeModel STModel Y x (actualWrittenABVelocity κ z (eAxis i)):=by
    calc
      _ = J (fderiv ℝ L z (eAxis i)) :=
        congrArg (fun m:SpaceTimeModel →L[ℝ] TVec (Y x) => m (eAxis i)) chain
      _ = _ := congrArg J (the_positive_quadrant_sends_all_four_real_tangent_columns_into_the_same_original_signed_Gaussian_source κ kk z az (eAxis i))
  let u:=actualWrittenABVelocity κ z (eAxis i);let v:=actualWrittenABVelocity κ z (eAxis j)
  have read(u v:SpaceTimeModel):
      B (Y x) (mfderiv NativeSpaceTimeModel STModel Y x u) (mfderiv NativeSpaceTimeModel STModel Y x v)=
        chartB (restMassActualNativeSpacetimeTensorPull Y B) x u v:=by
    change B (Y x) (J u) (J v)=_
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,chartB_axes]
    rfl
  change B (Y x) (mfderiv NativeSpaceTimeModel STModel (Y ∘ L) z (eAxis i))
    (mfderiv NativeSpaceTimeModel STModel (Y ∘ L) z (eAxis j))=_
  rw [pd i,pd j];exact read u v

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_tensor_read_through_the_actual_positive_exponential_logchart_is_the_native_Gaussian_tensor_on_its_literal_velocity_columns
