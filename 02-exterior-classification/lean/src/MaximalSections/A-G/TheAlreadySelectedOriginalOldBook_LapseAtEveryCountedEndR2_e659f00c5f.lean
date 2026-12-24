import C30RTod5EveryActualGravityBranchOfTheSameSolvedOldBookPaysItsWholeNativeJacobiLapseTraceWithoutChangingItsChosenCapOrSectionR2
import C30RTod5TheSameOriginalCountedTerminalClockSuppliesItsOwnPositiveAngularPeriodWithoutRechoosingItsPhysicalSourceR4

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The exact inner power envelope of the same cofinal solution and
its own original terminal record pay the final native Jacobi trace.
The compact finite-face proof and the zero-gravity angular estimate
use their original cases, not a shared assumed boundary value. -/
theorem c30rTod5_the_same_named_old_uncut_graph_and_its_actual_proved_power_heights_pay_the_whole_normalized_Jacobi_lapse_trace
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(one:N.a=1)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    (nA:N.electric=Qe.a)(nB:N.magnetic=Qe.b)(nP:N.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V₃}
    (K:RestMassActualOneGraphNativeADMBook H τ N f k)(tag:K.hasNativeWindows)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[T2Space ↥i.val][CompactSpace ↥i.val][Nonempty ↥i.val][PreconnectedSpace ↥i.val]
    [SecondCountableTopology ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(l s₀ B κ:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (zero:∀s>l,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y)
    (pc:Continuous (fun p:ℝ×↥i.val=>D.P.eval p.1 p.2))
    (physical:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i D raw U.time.t J₀):
    letI:=U.charted
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N f
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted κ X phase θ→
    C30RTod5ActualOldInnerPhysicalTravel N U.chart l κ X phase→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H f q))→
    (∀q∈U.chart.source,s₀≤(U.chart q).1→|f q|≤(if κ=0 then B+17*(Real.exp (-(U.chart q).1))^(-(1/2:ℝ))
      else B+5*(Real.exp (-s₀))^(1/2:ℝ)))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀ε>0,∃d:ℝ,∀q∈U.chart.source,d<(U.chart q).1→|K.N q|<ε:=by
  letI:=U.charted
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S X phase θ own travel fs ss law height sp
  let B' :=max 0 (B+5*(Real.exp (-s₀))^(1/2:ℝ))
  have B0:0≤B':=le_max_left _ _
  have oldB:B≤B':=(le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
  have period:=c30rTod5_the_actual_old_matched_terminal_book_already_pays_a_strict_positive_period_of_its_same_original_angular_action R P i D raw U.time.t J₀ physical
  exact c30rTod5_all_original_choices_in_the_same_actual_old_book_pay_their_whole_normalized_Jacobi_lapse_trace
    adm N Qe one qa qb qψ nA nB nP K tag R P i D old U raw J₀ l s₀ B' κ B0 cycles zero pc period
    X phase θ own travel fs ss law
    (by
      intro kp q hq hd
      have h:=height q hq hd
      rw [if_neg kp.ne'] at h
      exact h.trans (le_max_right _ _))
    (by
      intro kz q hq hd
      have h:=height q hq hd
      rw [if_pos kz] at h
      exact h.trans (add_le_add_left oldB _))
    sp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_named_old_uncut_graph_and_its_actual_proved_power_heights_pay_the_whole_normalized_Jacobi_lapse_trace
