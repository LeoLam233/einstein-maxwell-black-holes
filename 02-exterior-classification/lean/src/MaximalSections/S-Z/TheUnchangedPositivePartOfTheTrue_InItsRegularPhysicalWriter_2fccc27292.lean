import C30RTod5TheTruePositiveNormalZoomIntoTheActualExteriorUsesItsOwnSmoothSubtypeWriterAndExactOriginalMetric
import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- The regular metric for the odd reflection is already the original
physical pull on the positive quadrant. This follows by recharting the
same signed extension; it does not choose another Lorentz tensor or
assert actual events on the other side of the boundary. -/
theorem c30rTod5_the_true_regular_rechart_of_the_signed_extension_keeps_the_literal_original_exterior_metric
    (X:E→M)(G:Cov2)(μ ν:ℝ)(W:Set E):
    let L:=c30rTod6PhysicalNullRelabel μ ν
    let B:=actualCoordinatePull L G
    (∀z∈W,ContMDiffAt NativeSpaceTimeModel STModel ∞ X (L z)) →
    (∀z∈W,G (L z)=restMassActualNativeSpacetimeTensorPull X H.g (L z)) →
    EqOn B (restMassActualNativeSpacetimeTensorPull (X ∘ L) H.g) W:=by
  intro L B smooth raw z hz
  have f:DifferentiableAt ℝ (fun w:E=>L w) z:=L.differentiableAt
  have same:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X (X ∘ L) H.g (fun w:E=>L w) z f ((smooth z hz).mdifferentiableAt (by simp))
    (Eventually.of_forall (fun _=>rfl))
  rw [same]
  unfold B actualCoordinatePull
  rw [raw z hz]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_regular_rechart_of_the_signed_extension_keeps_the_literal_original_exterior_metric
