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
variable {K : Set (C30RBase H)} {d : K→ℝ} {J I : Type*} [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
  {L : (ℝ×Ω)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S₀ : Set ℝ}

/-- The coframe has the exact same cap angular velocity as the path
tangent, including on the negative written copy. Uniform comparison in
one compact normalized parameter-and-material room therefore applies
at every physical parameter to the installed metric's actual ADM
interpolation, with exactly the same signed cap and travel frame. -/
theorem c30rTod5_the_same_installed_physical_switch_pays_its_literal_model_phase_at_every_closed_parameter_from_its_own_two_scaled_tensors
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (C₀:C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀)
    (cap:∀ j,W.model j=C₀.writtenModel j)
    (old:Bool×C30RBase H)(terminal:J)
    {Y:Type*}[TopologicalSpace Y](B:Set Y)(Bc:IsCompact B)
    (N:Y→C30RTod5AnnulusTensor)(Ns:ContinuousOn N B)
    (temporal:∀ y∈B,(N y).det<0 ∧ ((N y)⁻¹) 0 0<0) :
    let C:=A.closedWrittenDoubleCover.repackNative L
    let W₀:=(W.physicalRoomBook old terminal).physicalFilling
    let Z:=W.actualWholePhysicalFill old terminal
    ∃ δ>0,∀ z∈B,∀(j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d),
      x∈W₀.room (.switch j p)→
      ∀ (s:ℝ),s∈S₀→∀ (a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0),
      let y:=(C.chart (.inr j)) x
      let m:=C₀.drift j (s,y)
      let E:=c30rTod5PhysicalCapTravelFrame L a b c ha hb hc m
      let P:=actualChartJacobian E (0:SpaceTimeModel)
      let raw:=W₀.G (.switch j p) s y
      let model:=C₀.writtenModel j s y
      P.transpose*model*P=N z →
      dist (P.transpose*raw*P) (N z)<δ →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-m))
      actualFillingPair4 (Z.actualTensor s (.inr j) y) v v<0 :=by
  intro C W₀ Z
  obtain ⟨δ,δp,close⟩:=
    c30rTod5_the_original_filling_cutoff_has_its_actual_model_phase_from_the_same_scaled_end_closeness B Bc N Ns temporal
  refine ⟨δ,δp,?_⟩
  intro z hz j p x X s hs a b c ha hb hc y m E P raw model hn hr v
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
  have exactModel:W₀.M i s y=model:=congrFun (congrFun (cap j) s) y
  have read:Z.actualTensor s (.inr j) y=c30rTod5GenuineNativeTemporalCutoff raw model χ:=by
    have ht:=W₀.actual_physical_filling_reads_its_written_home s hs i x X
    change Z.actualTensor s (.inr j) y=W₀.tensor i s y at ht
    rw [ht]
    unfold C30RTod5PhysicalRawAndModelSource.tensor
    rw [t]
    change c30rTod5GenuineNativeTemporalCutoff raw (W₀.M i s y) χ=_
    rw [exactModel]
  have direct: v=WithLp.toLp 2 (Fin.cases (1:ℝ) (-actualFillingReadOriginalADMShift model)):=
    (c30rTod5_the_inverse_of_the_installed_cap_reads_its_own_exact_physical_angular_travel_phase C₀ j s hs y yC).2.1
  rwa [read,direct]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_installed_physical_switch_pays_its_literal_model_phase_at_every_closed_parameter_from_its_own_two_scaled_tensors
