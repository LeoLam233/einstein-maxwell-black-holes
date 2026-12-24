import C30RTod5TheExactDegenerateGaussianClockAndLogDepthHaveTheirOriginalShearedCoframeAndNoExtraAngularDerivativeR2
import C30RTod5TheUnchangedGaussianMetricPaysAnIntrinsicSpatialGapInTheSamePowerClock
import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_NEGATIVE_INVERSE_NORM_OF_THE_FOUR_RADIAL_COVECTOR_ROWS_PRODUCES_THE_TRUE_TIMELIKE_DUAL_OF_THE_PHYSICAL_SCALAR_ITSELF_UNDER_A_REAL_CHART_M76

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "P₂" => ℝ×ℝ
local notation "X₄" => ℝ×(ℝ×(ℝ×ℝ))

def c30rTod5GaussianClockWrittenColumns (a σ : ℝ) (u : X₄) : Ix4→ℝ :=
  ![σ*u.1+a*u.2.1,u.2.1,u.2.2.1,u.2.2.2]

/-- Shearing the two actual Gaussian columns after their physical
rescaling keeps the *same* angular screen and exact mixed radial
coefficients. All tangent pairings are read in the original metric.
In particular the angular covector is not reselected to force a sign. -/
theorem c30rTod5_the_literal_gaussian_metric_shape_in_its_actual_power_clock_columns_has_the_unscaled_positive_screen_and_same_radial_spatial_gap
    {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g:MetricField M) (Y:SpaceTimeModel→M) (z:SpaceTimeModel)
    (r a σ f k₁ k₂ p q s:ℝ) (rp:0<r)
    (raw : restMassActualNativeSpacetimeTensorPull Y g z=gncMetricMat (r^2*f) (r*k₁) (r*k₂) p q s) :
    let D:=mfderiv STModel STModel Y z
    let G:=fun (u v:X₄)=>g (Y z) (D (c30rTod5GaussianSpatialTemporalColumns a σ r u))
      (D (c30rTod5GaussianSpatialTemporalColumns a σ r v))
    let G₀:=gncMetricMat f k₁ k₂ p q s
    (∀ u v : X₄,G u v=frameTwoEval G₀
      (c30rTod5GaussianClockWrittenColumns a σ u) (c30rTod5GaussianClockWrittenColumns a σ v)) ∧
    ∀ b (w:P₂), G (0,(b,w)) (0,(b,w)) =
       (2*a+a^2*f)*b^2+2*a*b*(k₁*w.1+k₂*w.2)+
        (p*w.1^2+2*q*w.1*w.2+s*w.2^2) := by
  intro D G G₀
  let A : Cov2 := restMassActualNativeSpacetimeTensorPull Y g
  let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := D
  let B : ChartBilinear := (g (Y z)).bilinearComp J J
  have slots(i j:Ix4):A z i j=B (eAxis i) (eAxis j):=rfl
  have full (u v:SpaceTimeModel) :
      g (Y z) (D u) (D v)=frameTwoEval (A z) u.ofLp v.ofLp :=
    (norm_chartB_eq_bilinear_from_same_axes A z u v B slots).symm.trans
      (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
        A z u.ofLp v.ofLp).symm
  have read(u v:X₄) : G u v=frameTwoEval G₀
      (c30rTod5GaussianClockWrittenColumns a σ u) (c30rTod5GaussianClockWrittenColumns a σ v) := by
    rw [show G u v=frameTwoEval (A z) (c30rTod5GaussianSpatialTemporalColumns a σ r u).ofLp
      (c30rTod5GaussianSpatialTemporalColumns a σ r v).ofLp from full _ _,show A z=_ from raw]
    simp [G₀,frameTwoEval,c30rTod5GaussianSpatialTemporalColumns,c30rTod5GaussianClockWrittenColumns,
      Matrix.mulVec,dotProduct,Fin.sum_univ_four,gncMetricMat,eAxis]
    field_simp [rp.ne'] <;> ring
  refine ⟨read,?_⟩
  intro b w
  rw [read]
  simp [G₀,frameTwoEval,Matrix.mulVec,dotProduct,Fin.sum_univ_four,gncMetricMat,
    c30rTod5GaussianClockWrittenColumns]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_gaussian_metric_shape_in_its_actual_power_clock_columns_has_the_unscaled_positive_screen_and_same_radial_spatial_gap