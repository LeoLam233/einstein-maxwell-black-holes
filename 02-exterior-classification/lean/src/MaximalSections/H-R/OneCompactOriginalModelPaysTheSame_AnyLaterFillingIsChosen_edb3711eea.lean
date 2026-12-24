import C30RTod5TheTimeOneTravelPhaseAndBothPhysicalScaleColumnsMakeOneExactInvertibleNativeSwitchFrameR2
import C30RTod5TheADMShiftOfTheInstalledPhysicalCapIsExactlyItsActualAngularPhaseInTheNativeSignedChartR4
import C30RTod5TheRegisteredOriginalCollarGeometryAndEndModelsProduceTheWholePhysicalDoubleR4
import C30RTod5TheTwoIdenticalOriginalCopiesAndTheActualModelPlateauxGiveTheSameReflectionR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Ω" => (ℝ×ℝ)
variable {J I : Type*} [Fintype I]

/-- This tolerance depends only on the fixed compact physical model,
not on where the late cut is placed or which actual signed page
receives its chart. That quantifier order is what permits one cofinal
family of cuts to consume the uniform physical asymptotic price. -/
theorem c30rTod5_the_original_fixed_model_selects_one_uniform_switch_time_direction_tolerance_before_all_later_physical_cuts
    {Y:Type*}[TopologicalSpace Y](B:Set Y)(Bc:IsCompact B)
    (N:Y→C30RTod5AnnulusTensor)(Ns:ContinuousOn N B)
    (temporal:∀ y∈B,(N y).det<0 ∧ ((N y)⁻¹) 0 0<0) :
    ∃ δ>0,
    ∀ {K : Set (C30RBase H)} {d : K→ℝ}
      {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
      {L : (ℝ×Ω)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S₀ : Set ℝ}
      (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
      (C₀:C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀),
    (∀ j,W.model j=C₀.writtenModel j)→
    ∀ (old:Bool×C30RBase H)(terminal:J),
    let C:=A.closedWrittenDoubleCover.repackNative L
    let W₀:=(W.physicalRoomBook old terminal).physicalFilling
    let Z:=W.actualWholePhysicalFill old terminal
    ∀ z∈B,∀(j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d),
      x∈W₀.room (.switch j p)→
      ∀ (a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0),
      let y:=(C.chart (.inr j)) x
      let m:=C₀.drift j (1,y)
      let E:=c30rTod5PhysicalCapTravelFrame L a b c ha hb hc m
      let P:=actualChartJacobian E (0:SpaceTimeModel)
      let raw:=W₀.G (.switch j p) 1 y
      let model:=C₀.writtenModel j 1 y
      P.transpose*model*P=N z →
      dist (P.transpose*raw*P) (N z)<δ →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-m))
      actualFillingPair4 (Z.actualTensor 1 (.inr j) y) v v<0 :=by
  obtain ⟨δ,δp,close⟩:=
    c30rTod5_the_original_filling_cutoff_has_its_actual_model_phase_from_the_same_scaled_end_closeness B Bc N Ns temporal
  refine ⟨δ,δp,?_⟩
  intro K d A L R S₀ D Q W C₀ cap old terminal C W₀ Z z hz j p x X a b c ha hb hc y m E P raw model hn hr v
  let i:C30RTod5ActualFillRoomIndex (C30RBase H) J:=.switch j p
  have xC:x∈(C.chart (.inr j)).source:=W₀.atHome i X
  have yC:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source xC
  have t:W₀.kind i=.switch (R.label j):=rfl
  let χ:=W₀.cut i y
  have cI:χ∈Icc (0:ℝ) 1:=W₀.cutBounds i (R.label j) t x X
  obtain ⟨pu,pt,ps,_⟩:=
    c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row L a b c ha hb hc m
  have hm:dist (P.transpose*model*P) (N z)<δ:=by rw [hn,dist_self]; exact δp
  have endPrice:=close z hz raw model (P.transpose*raw*P) (P.transpose*model*P) P a χ cI ha pu rfl rfl pt ps hr hm
  have exactModel:W₀.M i 1 y=model:=congrFun (congrFun (cap j) 1) y
  have read:Z.actualTensor 1 (.inr j) y=c30rTod5GenuineNativeTemporalCutoff raw model χ:=by
    have ht:=W₀.actual_physical_filling_reads_its_written_home 1 W.one i x X
    change Z.actualTensor 1 (.inr j) y=W₀.tensor i 1 y at ht
    rw [ht]
    unfold C30RTod5PhysicalRawAndModelSource.tensor
    rw [t]
    change c30rTod5GenuineNativeTemporalCutoff raw (W₀.M i 1 y) χ=_
    rw [exactModel]
  have direct: v=WithLp.toLp 2 (Fin.cases (1:ℝ) (-actualFillingReadOriginalADMShift model)):=
    (c30rTod5_the_inverse_of_the_installed_cap_reads_its_own_exact_physical_angular_travel_phase C₀ j 1 W.one y yC).2.1
  rwa [read,direct]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_fixed_model_selects_one_uniform_switch_time_direction_tolerance_before_all_later_physical_cuts

