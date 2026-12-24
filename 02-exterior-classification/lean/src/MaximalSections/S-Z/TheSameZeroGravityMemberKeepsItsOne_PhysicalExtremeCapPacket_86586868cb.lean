import C30RTod5TheGenuineZeroGravityMemberOfItsAlreadySolvedOriginalClockRosterPaysTheWholeNativeOldJacobiLapseTraceWithoutChoosingAnotherMaterialEndR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Take the zero branch of the already chosen physical cap, before any
new chart or height is selected. The entire original charged packet is
kept as a single witness together with its own Gaussian model. -/
theorem c30rTod5_the_selected_zero_gravity_cap_returns_its_same_actual_original_normalized_model_without_dropping_its_physical_packet
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[T2Space ↥i.val][CompactSpace ↥i.val][Nonempty ↥i.val][PreconnectedSpace ↥i.val]
    [SecondCountableTopology ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(l:ℝ):
    letI:=U.charted
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted 0 X phase θ→
    ∃(up:Bool)(T:ℝ)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(n:(p:ℝ×↥i.val)→TVec (V p))
      (model:ActualNativeCofinalNormalizedChargedGaussianModel R P i up T U.charted D.P u V n 0),
      let j:=fun (r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • n w)
      0<T ∧ (∀y∈i.val,P T y=y) ∧ θ=chartAt Ω ∧
      OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N Qe R i D up U.charted j J₀ X:=by
  classical
  letI:=U.charted
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro X phase θ own
  rcases own with ordinary|full|missing
  · obtain ⟨up,T,u,V,n,model,tp,per,theta,_,kind⟩:=ordinary
    rcases kind with ex|pos
    · exact ⟨up,T,u,V,n,model,tp,per,theta,ex.2⟩
    · exact False.elim (lt_irrefl (0:ℝ) pos.1)
  · obtain ⟨B,v,h,openEmb,η,G,A,kp,_⟩:=full
    exact False.elim (lt_irrefl (0:ℝ) kp)
  · obtain ⟨η,G,A,kp,_⟩:=missing
    exact False.elim (lt_irrefl (0:ℝ) kp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_selected_zero_gravity_cap_returns_its_same_actual_original_normalized_model_without_dropping_its_physical_packet
