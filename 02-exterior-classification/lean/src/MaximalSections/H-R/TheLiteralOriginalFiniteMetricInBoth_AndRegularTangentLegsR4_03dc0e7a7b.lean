import C30RTod5TheTruePositiveNormalZoomIntoTheActualExteriorUsesItsOwnSmoothSubtypeWriterAndExactOriginalMetric
import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- The regular signed metric agrees with the genuinely zoomed metric
on every pair of vectors when its two null rulers and its physical
constant unit are kept. It is the one original tensor in the same
positive exterior; the extension outside that open side is irrelevant. -/
theorem c30rTod5_the_same_literal_original_finite_metric_in_its_regular_and_scaled_physical_writers_pays_every_tangent_pair
    (X:E→M)(B:Cov2)(μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω)(z:E):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let L:=c30rTod6PhysicalNullRelabel μ ν
    let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let D:=ε⁻¹ • fderiv ℝ F z
    ContMDiffAt NativeSpaceTimeModel STModel ∞ X (L (F z)) →
    B (F z)=restMassActualNativeSpacetimeTensorPull (X ∘ L) H.g (F z) →
    ∀a b,chartB G z a b=chartB B (F z) (D a) (D b):=by
  intro F L G D xs write a b
  let f:=fun w:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
  let Xr:=X ∘ f
  let Xb:=X ∘ L
  let U:=restMassActualNativeSpacetimeTensorPull Xb H.g
  have cc:=c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room
    μ ν κ ε kp ep y
  have abs(w:E):L (F w)=f w:=cc.2.1 w
  have fs:ContDiff ℝ ∞ f:=contDiff_const.add
    ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.const_smul ε)
  have fd:DifferentiableAt ℝ f z:=fs.differentiable (by simp) z
  have FD:DifferentiableAt ℝ F z:=cc.1.differentiable (by simp) z
  have xu:MDifferentiableAt NativeSpaceTimeModel STModel X (f z):=
    (abs z) ▸ xs.mdifferentiableAt (by simp)
  have Lc:ContDiff ℝ ∞ (fun w:E=>L w):=L.contDiff
  have Ls:ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ (fun w:E=>L w) (F z):=
    (contMDiff_iff_contDiff.mpr Lc).contMDiffAt
  have xs₁:MDifferentiableAt NativeSpaceTimeModel STModel X (L (F z)):=
    xs.mdifferentiableAt (by simp)
  have xb:MDifferentiableAt NativeSpaceTimeModel STModel Xb (F z):=
    xs₁.comp (F z) (Ls.mdifferentiableAt (by simp))
  have j:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X Xr H.g f z fd xu (Eventually.of_forall (fun _=>rfl))
  have recut:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    Xb Xr H.g F z FD xb (Eventually.of_forall (fun w=>congrArg X (abs w).symm))
  have A:normalizedRindlerShapeJacobian f z=actualChartJacobian f z:=by
    ext i j
    exact (actual_axis_jacobian f z fd i j).symm
  have raw:G z=ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Xr H.g z:=by
    rw [j]
    unfold G c30rTod6OriginalPhysicalPositiveZoom actualCoordinatePull
    rw [←A]
  have scaled(C:Cov2)(p:E)(c:ℝ)(u v:E):chartB (fun w=>c • C w) p u v=c*chartB C p u v:=by
    simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have simple(x w:E):chartB U (F z) x w=chartB B (F z) x w:=by
    simp only [chartB_eval,write,U,Xb]
  calc
    chartB G z a b=chartB (fun w=>ε⁻¹^2 • actualCoordinatePull F U w) z a b:=by
      simp only [chartB_eval,raw,recut,U]
    _=ε⁻¹^2*chartB (actualCoordinatePull F U) z a b:=scaled _ _ _ _ _
    _=ε⁻¹^2*chartB U (F z) (fderiv ℝ F z a) (fderiv ℝ F z b):=
      congrArg (fun v:ℝ=>ε⁻¹^2*v) (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F U z FD a b)
    _=chartB B (F z) (D a) (D b):=by
      rw [simple]
      simp only [D,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
      ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_literal_original_finite_metric_in_its_regular_and_scaled_physical_writers_pays_every_tangent_pair
