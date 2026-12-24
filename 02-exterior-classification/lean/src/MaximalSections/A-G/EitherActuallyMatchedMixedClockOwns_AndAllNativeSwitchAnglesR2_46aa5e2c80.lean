import C30RTod5TheSameMixedCapAngleAndPhysicalRindlerRoomsGiveOneFinitePositiveOldTravelWidthBeforeTheActualCutoffR3
import C30RSeatEndsTheVerySameCanonicalFamiliesOfBothActualMixedTerminalWritersRetainTheirExactOriginalMarkedAngularTransportAtEveryRealTimeBetweenTwoPositiveNormalEvents

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


/-- The common original clock consumes the actual marked mixed
writer, in either attained branch. The chosen cap, the finite
receiving rooms and the old uncut timelike trajectory use its
identical measured normal atlas and recorded all-real-time flow. -/
theorem c30rTod5_the_actual_mixed_canonical_clock_chooses_one_native_cap_with_its_true_uncut_trajectory_and_the_same_genuine_switch_receiving_angles_and_its_whole_marked_flow
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K][CompactSpace C]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    (Qe:ActualNormalizedErnstPotentials H)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(P:StationaryFlow C)
    (pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))(write:ℝ→C→M)
    (phys:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare
      H adm Qe P mark W.time.t write)
    (read:∀s>l,∀y,(N.product (0,W.chart.symm (s,y))).val=write s y):
    letI:ChartedSpace Ω C:=W.charted
    ∃(κ η:ℝ)(G:Ω×K→M),0<κ ∧ 0<η ∧ OriginalFiniteTrueAllTimeRindlerAtlas H G κ ∧
    (∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
    (∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y))) ∧
    (∀s p,p∈truePositiveNormalSquare η→
      clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→∀y,
      H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (P.eval s y))) ∧
    (    ∃ (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
      (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
      (phase:C30RTod5ActualCommonCapAngularPhase X)
      (θ:C→OpenPartialHomeomorph C Ω)(F:Finset C)(K₀:C→Set C)(d:ℝ),
      phase.action=P ∧ phase.ang=1 ∧ phase.drift=0 ∧ (∀y,X.Γ y=1) ∧
       0<d ∧ (∀y,∃j∈F,y∈K₀ j) ∧ (∀j∈F,IsCompact (K₀ j) ∧ K₀ j⊆(θ j).source) ∧
       (∀s>l,Real.exp (-s)<d→∀y:C,
         let curve (t:ℝ):M:=(N.product (t,W.chart.symm (s,phase.action.eval (-(phase.ang*t)) y))).val
         H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
       ∀j:C,(θ j).source=mark ⁻¹' (A (mark j)).near ∧ j∈(θ j).source ∧
        (∀z,(θ j) z=(A (mark j)).θ (mark z)) ∧
        (∀z,(θ j).symm z=mark.symm ((A (mark j)).θ.symm z)) ∧
        ContMDiffOn PC PC ∞ (θ j) (θ j).source ∧
        ContMDiffOn PC PC ∞ (θ j).symm (θ j).target ∧
        ∀y∈(θ j).source,
          c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=
              c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y) ∧
          (∀v:Ω,v≠0→0<c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y) v v) ∧
          DifferentiableAt ℝ ((A (mark y)).θ∘(A (mark j)).θ.symm:Ω→Ω) (θ j y) ∧
          let move (z:ℝ×Ω):Ω:=(A (mark j)).θ
            (mark (P.eval z.1 (mark.symm ((A (mark j)).θ.symm z.2))))
          HasFDerivAt move (fderiv ℝ move (0,θ j y)) (0,θ j y) ∧
            fderiv ℝ move (0,θ j y) (1,0)=mfderiv PC PC (θ j) y (X.Y y)):=by
  classical
  letI:ChartedSpace Ω C:=W.charted
  obtain ⟨_,_,_,κ,T,a,η,G,Z,ρ,kp,tp,ap,rate,ep,per,model,_,_,geom,cut,_,inside,ret,move⟩:=phys
  have event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y):=
    fun s hs y=>(read s hs y).trans (cut s y)
  have flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)):=by
    intro r hr t y moved
    have hmov:clockedOriginalNormalMove κ t (r,r)=(r*Real.exp (κ*t),r*Real.exp (-(κ*t))):=by
      simp only [clockedOriginalNormalMove,mul_comm]
    exact (move (r,r) ⟨hr,hr⟩ t (hmov.symm ▸ moved) y).trans
      (congrArg (fun p:Ω=>G (p,mark (P.eval t y))) hmov)
  exact ⟨κ,η,G,kp,ep,model,event,flight,(fun s p hp hq y=>move p hp s hq y),
    c30rTod5_the_actual_mixed_rim_installs_its_one_native_cap_with_a_finite_positive_width_for_its_unchanged_timelike_original_travel
      adm N W l late mark G κ η kp ep model event P pc flight⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_canonical_clock_chooses_one_native_cap_with_its_true_uncut_trajectory_and_the_same_genuine_switch_receiving_angles_and_its_whole_marked_flow
