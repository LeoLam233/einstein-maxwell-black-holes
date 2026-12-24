import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4
import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2
import C30RTod5TheSamePhysicalDoublePaysItsEntireFourDimensionalNativeCocycleAtEveryActualTimeAndOriginalSpatialOverlapR3
import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix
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


/-- The imposed outer model has zero shift as a physical stationary
tensor on both pages, including its genuine pure joined seam. Zero
mixed slots survive every spatial recut of this same true double. -/
theorem c30rTod5_every_actual_stationary_room_of_the_pure_outer_cap_has_the_same_zero_time_space_mixing
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (P:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R ({(1:ℝ)}:Set ℝ))
    (old:Bool×C30RBase H)(terminal:T)(j:T)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (outer:P.kind (R.label j)=.asymptoticallyFlat)
    (x:ActualFillingDouble d)(inCap:x∈R.physicalRoom (.cap j))
    (src:x∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).source)
    (i:C30RTod5SignedFillIndex H T)
    (xs:x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let F:=W.actualWholePhysicalFill old terminal
    ∀a:Ix3,F.actualTensor 1 i (C.chart i x) a.succ 0=0:=by
  intro C F
  let r:C30RTod5SignedFillIndex H T:=.inr j
  let y:=C.chart r x
  let X:=P.producesIntrinsicCaps
  have eq:F.actualTensor 1 r y=X.writtenModel j 1 y:=by
    have a: F.actualTensor 1 r y=W.model j 1 y:=
      (W.physicalRoomBook old terminal).physicalFilling.actual_physical_filling_reads_its_written_home
        1 W.one (.cap j) x inCap
    rw [a,same]
  have drift:X.drift j (1,y)=0:=by
    rw [(c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units P j 1 y).2.2.2]
    simp [outer]
  have slots(a:Ix3):F.actualTensor 1 r y a.succ 0=0:=by
    rw [eq]
    change c30rTod5ActualSignedTubeMatrix L (X.timeWeight j (1,y)) (X.radialWeight j (1,y))
      (X.screen j (1,y)) (X.drift j (1,y)) a.succ 0=_
    rw [drift]
    have zero:rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0:=by
      ext ii jj
      simp [rankTerm_slot]
    have term:(fun k:Ix3=>(L (0,(0:E))) k)=(fun _=>0):=by
      funext k
      change (L (0:(ℝ×E))) k=0
      rw [map_zero]
      rfl
    change actualFillingADMShiftMatrix _ (fun k:Ix3=>(L (0,(0:E))) k) 1 _ _=_
    rw [term]
    have zr:actualFillingADMSpatialShift (fun _ : Ix3=>(0:ℝ))=(fun _ : Ix4=>0):=by
      funext k
      cases k using Fin.cases <;> rfl
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zr,
      one_mul,div_one,zero_smul,zero_mul,one_smul,zero,add_zero,Matrix.transpose_one,
      Matrix.one_mul,Matrix.mul_one,c30rTod5ActualTimeSpatialBlock,Fin.cases_succ,Fin.cases_zero]
  let J:=actualSpatialTransferMatrix (fderiv ℝ (C.trueTransition i r) (C.chart i x))
  let B:=actualFillingStationaryBlock J
  let m:=F.actualTensor 1 r y
  have cv:F.actualTensor 1 i (C.chart i x)=B.transpose*m*B:=
    F.glued_covariance W.one i r x ⟨xs,src⟩
  intro a
  rw [cv,Matrix.mul_apply,Fin.sum_univ_succ]
  have h:(B.transpose*m) a.succ 0=0:=by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [m,Matrix.transpose_apply,B,actualFillingStationaryBlock,Fin.cases_zero,
      Fin.cases_succ,slots,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  simp [B,actualFillingStationaryBlock,h]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_stationary_room_of_the_pure_outer_cap_has_the_same_zero_time_space_mixing
