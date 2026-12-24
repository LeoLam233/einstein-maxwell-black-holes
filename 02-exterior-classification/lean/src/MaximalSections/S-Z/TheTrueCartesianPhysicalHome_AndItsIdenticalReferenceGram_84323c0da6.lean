import C30RTod5EachGenuineCartesianReadAtOneActualOuterEventPaysBothGraphFrameChangesInEveryNativeSolverRoomR2
import C30RTod5EachExtraActualHarmonicCartesianReceiverKeepsReciprocalNativeDifferentialsToEveryOriginalRetainedPageChartR3
import C30RTod5BothActualSpatialAnnularRechartsAreMutualDifferentialsAndTransportTheSameGraphMatrixBothWaysR4
import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4

import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift
import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3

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
/-- The reference measure of the old solver is its original
time-zero Gram. The actual extra Cartesian coordinate from one
genuine installed room pays precisely this same Gram in every
chosen old solver coordinate. -/
theorem c30rTod5_one_physical_outer_cartesian_reader_transfers_to_any_exactly_registered_old_solver_with_its_same_reference_gram
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)(xp:0<d x.val.2)
    (old:Bool×C30RBase H)(terminal:T)(G:Matrix Ix4 Ix4 ℝ):
    letI:=H.actualOrbitChartedSpace
    let C:=A.closedWrittenDoubleCover.repackNative L
    let Z:=W.actualWholePhysicalFill old terminal
    ContMDiffOn CutModel CutModel ∞ k k.source→
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    (∃i:C30RTod5SignedFillIndex H T, x∈(C.chart i).source ∧
      ∃P:SpaceModel→SpaceModel,
        DifferentiableAt ℝ P (C.chart i x) ∧
        e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        Z.actualTensor 1 i (C.chart i x)=J.transpose*G*J)→
    letI:=C.sameChartedSpace d

    ∀(j:ActualFillingDouble d→C30RTod5SignedFillIndex H T)
      (J:∀w,w∈(C.chart (j w)).source),
      ∀(A':ActualSpatialMetricAtlas (ActualFillingDouble d))(F:C30RTod5ActualSameFillingSharpFamily A'),
        (∀x,A'.chart x=C.chart (j x))→
        (∀w y,A'.metric w y=actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j w) y))→
        (∀w y,F.G 1 w y=Z.actualTensor 1 (j w) y)→
        ∀p:ActualFillingDouble d,x∈(A'.chart p).source→
          let y:=(A'.chart p) x
          let H:=(F.nativeSharp 1).metricAt 0 p (actualFillingNativeADMRead p y)
          let f:=A'.chart p∘e.symm
          let J:=actualSpatialTransferMatrix (fderiv ℝ f (e x))
          let E:=actualFillingStationaryBlock J
          H.det<0 ∧ H.transpose=H ∧ A'.metric p y=actualFillingAdaptedSpatialMetric H ∧
            ContDiffAt ℝ ∞ f (e x) ∧ IsUnit J.det ∧ G=E.transpose*H*E:=by
  letI:=H.actualOrbitChartedSpace
  intro C Z ks ki home j JS A' F registered measured read p xs y Hy f J E
  letI:=C.sameChartedSpace d
  have hc:A'.chart p=C.chart (j p):=registered p
  have xo:x∈(C.chart (j p)).source:=hc ▸ xs

  have yy:y=C.chart (j p) x:=congrArg (fun q:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel=>q x) hc
  have eq:Hy=Z.actualTensor 1 (j p) y:=(F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y).trans (read p y)
  have gram:A'.metric p y=actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j p) y):=measured p y
  have syn:=Z.physical_sign_and_frame W.one (i:=j p) ((C.chart (j p)).map_source xo)
  obtain ⟨sm,Ju,rev⟩:=
    c30rTod5_one_actual_outer_cartesian_tensor_read_in_one_physical_home_has_its_native_graph_columns_in_every_solver_home
      N Q W k e fwd x xe xp old terminal G ks ki home (j p) xo
  have vf:f=(C.chart (j p))∘e.symm:=by unfold f;rw [hc]
  refine ⟨by rw [eq,yy];exact syn.1,by rw [eq,yy];exact syn.2.1,by rw [eq];exact gram,?_ ,?_ ,?_⟩
  · rw [vf]
    exact sm
  · dsimp only [J]
    rw [vf]
    exact Ju
  · dsimp only [E,J]
    rw [vf,eq,yy]
    exact rev

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_physical_outer_cartesian_reader_transfers_to_any_exactly_registered_old_solver_with_its_same_reference_gram
