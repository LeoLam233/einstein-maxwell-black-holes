import C30RTod5EachExtraActualHarmonicCartesianReceiverKeepsReciprocalNativeDifferentialsToEveryOriginalRetainedPageChartR3
import C30RTod5BothActualSpatialAnnularRechartsAreMutualDifferentialsAndTransportTheSameGraphMatrixBothWaysR4
import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4

import C30RTod5TheExactStationaryProductRefoliationOfTwoRealNativeSpatialMapsPaysTheFullOriginalHarmonicMetricInTheUncutReceiverR2
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2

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
theorem c30rTod5_the_unmodified_original_room_of_one_true_double_has_its_own_exact_cartesian_tensor_for_the_same_harmonic_inverse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)
    (old:Bool×C30RBase H)(terminal:T)(u:Bool×C30RBase H)
    (raw:x∈R.physicalRoom (.original u)):
    letI:=H.actualOrbitChartedSpace
    let C:=A.closedWrittenDoubleCover.repackNative L
    let E:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=restMassActualNativeSpacetimeTensorPull E H.g (restTimeWrittenSlice 0 (e x))
    ContMDiffOn CutModel CutModel ∞ k k.source→
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    ∃i:C30RTod5SignedFillIndex H T,x∈(C.chart i).source ∧
      ∃P:SpaceModel→SpaceModel,DifferentiableAt ℝ P (C.chart i x) ∧
        e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        (W.actualWholePhysicalFill old terminal).actualTensor 1 i (C.chart i x)=J.transpose*G*J:=by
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
  have val:(W.actualWholePhysicalFill old terminal).actualTensor 1 i y=
      c30rTod5RawFromOneActualOriginalHome N Q C i u.1 u.2 1 y:=
    WR.physicalFilling.actual_physical_filling_reads_its_written_home 1 W.one (.original u) x raw
  have ret:=
    (c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
        N Q A L W.native i u.1 u.2 x xi xi).2
  have rt:=
    c30rTod5_the_true_unmodified_original_spacetime_writer_and_harmonic_product_writer_read_the_same_tensor_under_their_exact_stationary_spatial_change
      N k V y B Bo yb map ki dp
  have Wrt:
      restMassActualNativeSpacetimeTensorPull (c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i) H.g
        (actualAxisRepack.symm (0,y))=
      (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))).transpose*
        restMassActualNativeSpacetimeTensorPull E H.g (restTimeWrittenSlice 0 (P y))*
        actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y)):=rt
  change (W.actualWholePhysicalFill old terminal).actualTensor 1 i y=
    (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))).transpose*G*
      actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P y))
  rw [val,ret,Wrt,Pxy]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unmodified_original_room_of_one_true_double_has_its_own_exact_cartesian_tensor_for_the_same_harmonic_inverse
