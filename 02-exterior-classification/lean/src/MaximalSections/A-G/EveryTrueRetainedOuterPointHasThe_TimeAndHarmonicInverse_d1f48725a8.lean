import C30RTod5EachActuallyRetainedExteriorPointHasItsTrueUncutCartesianTensorInItsPhysicalRawRoomWithoutAnAdditionalChoiceR2
import C30RTod5TheActualRawOuterSwitchKeepsItsLiteralHarmonicSignedPolarCongruenceAtEveryCanonicalParameterR2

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
theorem c30rTod5_two_exact_original_stationary_writers_read_the_current_sharp_tensor_under_their_genuine_cartesian_differential
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(s:ℝ)(k:OpenPartialHomeomorph Q SpaceModel)
    (u:SpaceModel→Q)(y:SpaceModel)(B:Set SpaceModel)(Bo:IsOpen B)(yb:y∈B)(ku:MapsTo u B k.source):
    letI:=H.actualOrbitChartedSpace
    let f:=k∘u
    let V:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let X:=fun z:E=>(N.product ((actualAxisRepack z).1,u (actualAxisRepack z).2)).val
    let G:=restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (f y))
    let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    DifferentiableAt ℝ f y→
    restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (actualAxisRepack.symm (0,y))=J.transpose*G*J:=by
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
    V X (c30rGlobalSharpTensor Qe s) F₀ t dF dv eq
  rw [T]
  change (actualChartJacobian F₀ t).transpose*restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe s) (F₀ t)*actualChartJacobian F₀ t=_
  rw [jac,w0,proj]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_two_exact_original_stationary_writers_read_the_current_sharp_tensor_under_their_genuine_cartesian_differential


namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

variable {M S E T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
 {L:(ℝ×E)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}
set_option maxHeartbeats 0 in
/-- The retained original room is not assumed to be in the terminal
atlas. Its genuine signed spatial inverse gives its own old ADM
Cartesian tensor through the literal uncut product. -/
theorem c30rTod5_the_unmodified_room_of_the_same_actual_positive_filling_reads_its_current_canonical_tensor_in_the_same_harmonic_inverse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)(s:ℝ)(hs:s∈S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)
    (old:Bool×C30RBase H)(terminal:T)(u:Bool×C30RBase H)
    (raw:x∈R.physicalRoom (.original u)):
    letI:=H.actualOrbitChartedSpace
    let C:=A.closedWrittenDoubleCover.repackNative L
    let E:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=restMassActualNativeSpacetimeTensorPull E (c30rGlobalSharpTensor Q s) (restTimeWrittenSlice 0 (e x))
    ContMDiffOn CutModel CutModel ∞ k k.source→
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    ∃i:C30RTod5SignedFillIndex H T,x∈(C.chart i).source ∧
      ∃P:SpaceModel→SpaceModel,DifferentiableAt ℝ P (C.chart i x) ∧
        e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        (W.actualWholePhysicalFill old terminal).actualTensor s i (C.chart i x)=J.transpose*G*J:=by
  letI:=H.actualOrbitChartedSpace
  intro C E G ks ki
  let i:C30RTod5SignedFillIndex H T:=.inl u
  let y:=C.chart i x
  let WR:=W.physicalRoomBook old terminal
  let V:=c30rTod5TrueOriginalOrbitReaderOfSignedRoom C i
  let P:=k∘V
  have xi:x∈(C.chart i).source:=WR.atHome (.original u) raw
  let B:=(C.chart i).target∩(C.chart i).symm ⁻¹' e.source
  have Bo:IsOpen B:=(C.chart i).continuousOn_symm.isOpen_inter_preimage (C.chart i).open_target e.open_source
  have yb:y∈B:=⟨(C.chart i).map_source xi,by
    change (C.chart i).symm (C.chart i x)∈e.source
    rw [(C.chart i).left_inv xi];exact xe⟩
  have map:MapsTo V B k.source:=fun w hw=>(fwd ((C.chart i).symm w) hw.2).1
  have lp:e∘(C.chart i).symm=ᶠ[𝓝 y]P:=
    (Bo.eventually_mem yb).mono (fun w hw=>(fwd ((C.chart i).symm w) hw.2).2)
  have Pxy:P y=e x:=by
    change k (((C.chart i).symm (C.chart i x)).val.2.val)=e x
    rw [(C.chart i).left_inv xi]
    exact (fwd x xe).2.symm
  have dp:DifferentiableAt ℝ P y:=by
    exact ((c30rTod5_the_real_harmonic_cartesian_chart_and_every_original_signed_page_chart_have_their_exact_two_smooth_transition_germs
      N Q W k e fwd u.1 u.2 x xe xi ks ki).2.2.1.differentiableAt (by simp)).congr_of_eventuallyEq lp.symm
  refine ⟨i,xi,P,dp,lp,?_⟩
  have val:(W.actualWholePhysicalFill old terminal).actualTensor s i y=
      c30rTod5RawFromOneActualOriginalHome N Q C i u.1 u.2 s y:=
    WR.physicalFilling.actual_physical_filling_reads_its_written_home s hs (.original u) x raw
  have ret:=
    (c30rTod5_the_true_raw_side_at_each_parameter_is_the_literal_canonical_tensor_of_its_original_stationary_writer
        N Q A L W.native i u.1 u.2 s x xi xi).2
  have rt:=
    c30rTod5_two_exact_original_stationary_writers_read_the_current_sharp_tensor_under_their_genuine_cartesian_differential
      N Q s k V y B Bo yb map ki dp
  have Wrt:
      restMassActualNativeSpacetimeTensorPull (c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i) (c30rGlobalSharpTensor Q s)
        (actualAxisRepack.symm (0,y))=
      (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))).transpose*
        restMassActualNativeSpacetimeTensorPull E (c30rGlobalSharpTensor Q s) (restTimeWrittenSlice 0 (P y))*
        actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y)):=rt
  change (W.actualWholePhysicalFill old terminal).actualTensor s i y=
    (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))).transpose*G*
      actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))
  rw [val,ret,Wrt,Pxy]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unmodified_room_of_the_same_actual_positive_filling_reads_its_current_canonical_tensor_in_the_same_harmonic_inverse
