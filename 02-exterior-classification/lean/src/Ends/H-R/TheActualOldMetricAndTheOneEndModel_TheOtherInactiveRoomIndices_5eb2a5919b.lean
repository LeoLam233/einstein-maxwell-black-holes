import C30RSeatEndsEveryStrictlyRetainedPhysicalPointOfTheActualCoreOrEndProvidesItsOwnOpenUnchangedOrbitNeighbourhoodAndBothInstalledFourTensorGermsR3
import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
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


open scoped Matrix.Norms.Elementwise

/-- Direct open-room identity on the registered transition.  Only the
named physical old-room anchor and the named end enter the three ADM
fields.  The defaults used to complete the cover do not enter them. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (inactiveOld:Bool×C30RBase H)(inactiveTerminal j:T)(q:Bool×C30RBase H)(s:ℝ)(sS:s∈S):
 let C:=A.closedWrittenDoubleCover.repackNative L
 ∀x∈R.physicalRoom (.switch j q),
 (W.actualWholePhysicalFill inactiveOld inactiveTerminal).actualTensor s (.inr j) (C.chart (.inr j) x)=
 c30rTod5GenuineNativeTemporalCutoff
  (c30rTod5RawFromOneActualOriginalHome D Q₀ C (.inr j) q.1 q.2 s (C.chart (.inr j) x))
  (W.model j s (C.chart (.inr j) x)) (c30rTod5ActualFiniteLabelRadialCutoff R.side R.lo R.hi x):=by
 intro C x live
 let W₀:=W.physicalRoomBook inactiveOld inactiveTerminal
 let F:=W₀.physicalFilling
 let room:C30RTod5ActualFillRoomIndex (C30RBase H) T:=.switch j q
 let y:=C.chart (.inr j) x
 have hz:x∈(C.chart (.inr j)).source:=R.physicalRoom_home room live
 have h₀:F.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (F.home room) (C.chart (F.home room) x)=F.tensor room s (C.chart (F.home room) x):=
   F.actual_physical_filling_reads_its_written_home s sS room x live
 change (W.actualWholePhysicalFill inactiveOld inactiveTerminal).actualTensor s (.inr j) y = _
 calc
  _ = F.tensor room s y := h₀
  _ = c30rTod5GenuineNativeTemporalCutoff (F.G room s y) (F.M room s y) (F.cut room y) := by
       unfold C30RTod5PhysicalRawAndModelSource.tensor
       rw [show F.kind room=.switch (R.label j) from rfl]
  _ = c30rTod5GenuineNativeTemporalCutoff
       (c30rTod5RawFromOneActualOriginalHome D Q₀ C (.inr j) q.1 q.2 s y) (W.model j s y)
       (c30rTod5ActualFiniteLabelRadialCutoff R.side R.lo R.hi ((C.chart (.inr j)).symm y)) := by rfl
  _ = _ := by rw [(C.chart (.inr j)).left_inv hz]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
