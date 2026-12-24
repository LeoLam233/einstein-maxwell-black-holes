import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5TheRegisteredOriginalCollarGeometryAndEndModelsProduceTheWholePhysicalDoubleR4
import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The cut and the raw metric are not rebuilt. The alternate
native spatial coordinate keeps the same product time; the
physical local rechart is exactly its block Jacobian in four
dimensions. -/
theorem c30rTod5_the_true_unmodified_original_spacetime_writer_and_harmonic_product_writer_read_the_same_tensor_under_their_exact_stationary_spatial_change
    (N:RestActualOriginalPhysicalEndReceipt H τ)(k:OpenPartialHomeomorph Q SpaceModel)
    (u:SpaceModel→Q)(y:SpaceModel)(B:Set SpaceModel)(Bo:IsOpen B)(yb:y∈B)(ku:MapsTo u B k.source):
    letI:=H.actualOrbitChartedSpace
    let f:=k∘u
    let V:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let X:=fun z:E=>(N.product ((actualAxisRepack z).1,u (actualAxisRepack z).2)).val
    let G:=restMassActualNativeSpacetimeTensorPull V H.g (restTimeWrittenSlice 0 (f y))
    let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    DifferentiableAt ℝ f y→
    restMassActualNativeSpacetimeTensorPull X H.g (actualAxisRepack.symm (0,y))=J.transpose*G*J:=by
  letI:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro f V X G J ki df
  let t:=actualAxisRepack.symm ((0:ℝ),y)
  let F₀:=c30rTod5StationaryLiftOfOriginalSpatialChange f
  have proj:actualAxisRepack t=(0,y):=actualAxisRepack.apply_symm_apply _
  obtain ⟨dF,jac⟩:=c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian f t
    ((congrArg Prod.snd proj).symm ▸ df)
  have w0:F₀ t=restTimeWrittenSlice 0 (f y):=by
    change actualAxisRepack.symm ((actualAxisRepack t).1,f (actualAxisRepack t).2)=_
    rw [proj]
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (0:ℝ)=(restTimeWrittenSlice 0 (f y)) 0
      simp [restTimeWrittenSlice,restSpatialToSpaceTime,restSpatialToSpaceTimeLinear,eAxis]
    · exact (rest_actual_graph_projection_slice 0 (f y)).symm
  have fy:f y∈k.target:=k.map_source (ku yb)
  have dy:ContMDiffOn STModel STModel ∞ V (restActualGraphProjection ⁻¹' k.target):=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth N.product k 1 N.productSmooth ki)
  have vv:F₀ t∈restActualGraphProjection ⁻¹' k.target:=by
    rw [w0]
    simpa only [mem_preimage,rest_actual_graph_projection_slice] using fy
  have dv:MDifferentiableAt STModel STModel V (F₀ t):=
    (dy.contMDiffAt ((k.open_target.preimage restActualGraphProjection.continuous).mem_nhds vv)).mdifferentiableAt (by simp)
  have openY:∀ᶠ w:E in 𝓝 t,(actualAxisRepack w).2∈B:=
    (continuous_snd.comp actualAxisRepack.continuous).continuousAt.eventually
      (Bo.eventually_mem (by change (actualAxisRepack t).2∈B;rw [proj];exact yb))
  have eq:X=ᶠ[𝓝 t] V∘F₀:=by
    filter_upwards [openY] with w ww
    change (N.product ((actualAxisRepack w).1,u (actualAxisRepack w).2)).val=
      (N.product ((1:ℝ)*(actualAxisRepack (F₀ w)).1,k.symm (actualAxisRepack (F₀ w)).2)).val
    have T:actualAxisRepack (F₀ w)=((actualAxisRepack w).1,f (actualAxisRepack w).2):=
      actualAxisRepack.apply_symm_apply _
    rw [T,one_mul,show f (actualAxisRepack w).2=k (u (actualAxisRepack w).2) from rfl,k.left_inv (ku ww)]
  have T:=EMClassification.C30RSeatEnds.the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    V X H.g F₀ t dF dv eq
  rw [T]
  change (actualChartJacobian F₀ t).transpose*restMassActualNativeSpacetimeTensorPull V H.g (F₀ t)*actualChartJacobian F₀ t=_
  rw [jac,w0,proj]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unmodified_original_spacetime_writer_and_harmonic_product_writer_read_the_same_tensor_under_their_exact_stationary_spatial_change
