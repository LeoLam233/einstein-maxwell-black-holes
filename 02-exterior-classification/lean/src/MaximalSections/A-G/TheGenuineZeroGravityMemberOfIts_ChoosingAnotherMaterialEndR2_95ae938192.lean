import C30RTod5TheActualOriginalExtremeEndPaysTheSameOldNativeJacobiLapseWithoutAnyExternalFixedAlphaHeightOnItsAlreadyRegisteredProduct
import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4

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

/-- One chosen zero-gravity element of the original physical roster.
Its genuine material screen and angle flow were already selected
for the cofinal old fill. That same branch and the actual whole old
section give the original Jacobi lapse trace on its normalized log
collar; the nonzero ordinary and either mixed branch at κ=0 are
excluded by their own strictly positive surface gravity. -/
theorem c30rTod5_one_fixed_zero_gravity_member_of_the_actual_original_old_book_produces_its_own_whole_normalized_Jacobi_lapse_trace_from_the_same_selected_cap
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(one:N.a=1)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V₃}
    (K:RestMassActualOneGraphNativeADMBook H τ N f k)(tag:K.hasNativeWindows)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[T2Space ↥i.val][CompactSpace ↥i.val][Nonempty ↥i.val][PreconnectedSpace ↥i.val]
    [SecondCountableTopology ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(l s₀ B:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (zero:∀s>l,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y):
    letI:=U.charted
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N f
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted 0 X phase θ→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H f q))→
    (∀q∈U.chart.source,s₀≤(U.chart q).1→|f q|≤B+17*(Real.exp (-(U.chart q).1))^(-(1/2:ℝ)))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀ε>0,∃d:ℝ,∀q∈U.chart.source,d<(U.chart q).1→|K.N q|<ε:=by
  classical
  letI:=U.charted
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro S X phase θ own fs ss law height sp
  rcases own with ordinary|full|missing
  · obtain ⟨up,T,u,V,n,model,tp,per,_,_,kind⟩:=ordinary
    rcases kind with ex|pos
    · letI:IsManifold I₂ ∞ ↥i.val:=model.2.1
      obtain ⟨_,A,Γ,W,Φ,packet,_⟩:=ex.2
      let p:H.actualOutsideOpen:=N.product (0,U.chart.symm (U.low+1,Classical.choice (inferInstance:Nonempty ↥i.val)))
      exact c30rTod5_the_same_actually_registered_zero_gravity_end_and_its_uncut_old_maximal_section_pay_their_original_native_Jacobi_lapse_on_the_whole_end
        N Qe one qa qb qψ K tag p R i up T tp per D U.charted u V n model cycles
        U.chart U.low l s₀ B U.target J₀ zero A Γ W Φ packet U.smooth.2 fs ss law height sp
    · exact False.elim (lt_irrefl (0:ℝ) pos.1)
  · obtain ⟨B,v,h,openEmb,η,G,A,kp,_⟩:=full
    exact False.elim (lt_irrefl (0:ℝ) kp)
  · obtain ⟨η,G,A,kp,_⟩:=missing
    exact False.elim (lt_irrefl (0:ℝ) kp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_zero_gravity_member_of_the_actual_original_old_book_produces_its_own_whole_normalized_Jacobi_lapse_trace_from_the_same_selected_cap
