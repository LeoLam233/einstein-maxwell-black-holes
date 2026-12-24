import C30RTod5OneActualMovingEndWriterOfTheSameUncutOldSectionInheritsItsOwnMaximalEquationAndFutureNormalInAnyPositiveMetricUnitsR2
import C30RTod6EveryFiniteJetOfTheSameTrueOriginalPhysicalRindlerBlowupIsUniformOnItsWholeCompactAngularAndSpacetimeWindow

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- A fixed genuine zoom only uses the true original exterior on its open
physical patch. Its literal normalized metric is exactly the physical
pullback of that same writer considered as a map into the original DOC. -/
theorem c30rTod5_the_same_original_positive_Rindler_zoom_is_smooth_into_the_actual_exterior_and_reads_its_true_metric_in_the_physical_units
    (X:E→M)(d:H.actualOutsideOpen)(μ ν κ ε:ℝ)(a:Ω)(W:Set E)(Wo:IsOpen W):
    let F:=fun z:E=>c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ z
    let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε a
    (∀z∈W,X (F z)∈H.outside)→
    (∀z∈W,ContMDiffAt NativeSpaceTimeModel STModel ∞ X (F z))→
    ∃Y:E→H.actualOutsideOpen,EqOn (fun w=>(Y w).val) (X∘F) W ∧
      ContMDiffOn NativeSpaceTimeModel STModel ∞ Y W ∧
      EqOn G (fun w=>ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull (fun z=>(Y z).val) H.g w) W:=by
  classical
  intro F G enter pay
  let Y:=fun w:E=>if h:X (F w)∈H.outside then ⟨X (F w),h⟩ else d
  have same:EqOn (fun w=>(Y w).val) (X∘F) W:=by
    intro w h
    simp only [Y,dif_pos (enter w h),Function.comp_apply]
  let Y₀:=fun w:E=>(Y w).val
  have FC:ContDiff ℝ ∞ F:=contDiff_const.add
    ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.const_smul ε)
  have regular:ContMDiffOn NativeSpaceTimeModel STModel ∞ Y W:=by
    intro w wW
    have near:Y₀=ᶠ[𝓝 w](X∘F):=(Wo.eventually_mem wW).mono (fun z hz=>same hz)
    have xc:ContMDiffAt NativeSpaceTimeModel STModel ∞ Y₀ w:=
      ((pay w wW).comp w ((contMDiff_iff_contDiff.mpr FC).contMDiffAt)).congr_of_eventuallyEq near
    exact ((ContMDiffAt.subtypeVal_comp_iff (I:=NativeSpaceTimeModel) (I':=STModel)
      H.actualOutsideOpen Y w).mp xc).contMDiffWithinAt
  refine ⟨Y,same,regular,?_⟩
  intro w wW
  have fd:DifferentiableAt ℝ F w:=FC.differentiable (by simp) w
  have read:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X Y₀ H.g F w fd ((pay w wW).mdifferentiableAt (by simp))
    ((Wo.eventually_mem wW).mono (fun q Q=>same Q))
  have J:normalizedRindlerShapeJacobian F w=actualChartJacobian F w:=by
    ext i j;exact (actual_axis_jacobian F w fd i j).symm
  change G w=ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Y₀ H.g w
  rw [read]
  unfold G c30rTod6OriginalPhysicalPositiveZoom actualCoordinatePull
  rw [←J]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_positive_Rindler_zoom_is_smooth_into_the_actual_exterior_and_reads_its_true_metric_in_the_physical_units
