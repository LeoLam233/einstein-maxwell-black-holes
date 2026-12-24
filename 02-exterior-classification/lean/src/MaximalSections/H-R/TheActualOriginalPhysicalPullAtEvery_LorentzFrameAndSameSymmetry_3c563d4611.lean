import C30RTod5TheActualWrittenOldFiniteLapseIsExactlyTheAbsoluteNativeJacobiLapseOnThatSamePhysicalSectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]

/-- The actual physical writer needs no extra assumption of an
abstract coordinate Lorentz frame. Its true four derivative
columns have full rank as soon as their original pullback is
nonsingular, and carry the given physical frame of the spacetime. -/
theorem c30rTod5_the_genuine_original_nondegenerate_metric_pull_of_a_true_physical_writer_carries_its_own_full_Lorentz_frame
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(z:E):
    let G:=restMassActualNativeSpacetimeTensorPull X H.g
    IsUnit (G z).det →
    (G z).transpose=G z ∧ ∃L:E≃L[ℝ]E,∀v w,
      chartB G z v w=graphMinkowskiPair (L v) (L w):=by
  intro G det
  let J:=mfderiv NativeSpaceTimeModel STModel X z
  have ji:Function.Injective J:=
    (c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull H.g X z det).1
  have js:Function.Surjective J:=(LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp ji
  obtain ⟨A,ar⟩:=H.lorentz (X z)
  let L₀:=LinearEquiv.ofBijective J.toLinearMap ⟨ji,js⟩
  let L:=L₀.toContinuousLinearEquiv.trans A
  refine ⟨?_,L,?_⟩
  · ext i j
    change H.g (X z) (J (eAxis j)) (J (eAxis i))=H.g (X z) (J (eAxis i)) (J (eAxis j))
    exact H.norm_original_g_is_symmetric_at_physical_tangents (X z) (J (eAxis j)) (J (eAxis i))
  intro v w
  rw [c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent]
  exact ar (J v) (J w)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_original_nondegenerate_metric_pull_of_a_true_physical_writer_carries_its_own_full_Lorentz_frame
