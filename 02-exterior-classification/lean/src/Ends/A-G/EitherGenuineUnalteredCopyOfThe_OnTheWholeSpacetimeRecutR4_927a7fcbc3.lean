import C30RTod5TheSameActualCausalTubePaysBothGenuineRetainedPhysicalCopiesR5
import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {T E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S : Set ℝ}


open C30RSeatEnds
/-- On a truly retained sheet, the installed tensor has exactly its original
clock and spatial coordinates as a germ. Nothing is asserted on the cap. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.unalteredSheetMetricInRealOrbitCoordinatesAsGerm
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old:Bool×C30RBase H)(terminal:T)(b:Bool)(p:C30RBase H)
 (q:SpaceTimeModel→C30RBase H)(t:SpaceTimeModel→ℝ)(z:SpaceTimeModel):
 let _ : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let i:C30RTod5SignedFillIndex H T:=.inl (b,p)
 (∀ᶠ w in 𝓝 z,q w∈e.source ∧ ∃h:q w∈K,(⟨q w,h⟩:K)∉R.baseClosed)→
 ∀s∈S,(fun w:SpaceTimeModel=>(W.actualWholePhysicalFill old terminal).actualTensor s i (e (q w)))
   =ᶠ[𝓝 z]fun w=>c30rGSharpFromOriginal D Q₀ p s (actualAxisRepack.symm (t w,e (q w))):=by
 intro inst e i inside s ss
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 filter_upwards [inside] with w hw
 obtain ⟨hk,ok⟩:=hw.2
 let point:K:=⟨q w,hk⟩
 have read:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b p point ok hw.1
 exact (congrArg (fun v:SpaceModel=>(W.actualWholePhysicalFill old terminal).actualTensor s i v) read.2.1).symm.trans (read.2.2 s ss (t w))

/-- The genuine stationary tensor of the physical double on the retained
sheet gives the material tensor after the actual full-rank reparametrization;
this transports first derivatives and both mean curvatures. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.unchangedActualSheetIsTheOriginalFourTensorOnItsWholeMaterialRecut
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old:Bool×C30RBase H)(terminal:T)(b:Bool)(p:C30RBase H)(X:SpaceTimeModel→M)
 (t:SpaceTimeModel→ℝ)(q:SpaceTimeModel→C30RBase H)(z:SpaceTimeModel)
 (reg:PhysicalRegularAt X z)(event:X=ᶠ[𝓝 z]fun w=>(D.product (t w,q w)).val):
 let _:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let i:C30RTod5SignedFillIndex H T:=.inl (b,p)
 let F:=fun w:SpaceTimeModel=>actualAxisRepack.symm (t w,e (q w))
 (∀ᶠ w in 𝓝 z,q w∈e.source ∧ ∃h:q w∈K,(⟨q w,h⟩:K)∉R.baseClosed)→
 ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 ∀s∈S,(fun w:SpaceTimeModel=>(actualChartJacobian F w).transpose*
   (W.actualWholePhysicalFill old terminal).actualTensor s i (e (q w))*actualChartJacobian F w)
    =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s):=by
 intro inst e i F inside
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 obtain ⟨sm,unit,_,_,raw⟩:=
   the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ D Q₀ X t q p z reg event inside.self_of_nhds.1
 refine ⟨sm,unit,?_⟩
 intro s ss
 have h:=W.unalteredSheetMetricInRealOrbitCoordinatesAsGerm old terminal b p q t z inside s ss
 filter_upwards [h,raw s] with w hw rwG
 change (actualChartJacobian F w).transpose*_*(actualChartJacobian F w)=_
 rw [hw];exact rwG

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.unalteredSheetMetricInRealOrbitCoordinatesAsGerm
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.unchangedActualSheetIsTheOriginalFourTensorOnItsWholeMaterialRecut
