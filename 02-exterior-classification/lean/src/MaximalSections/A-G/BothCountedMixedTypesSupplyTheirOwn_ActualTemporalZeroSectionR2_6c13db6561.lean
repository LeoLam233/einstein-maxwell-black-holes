import C30RTod5TheActualMixedCountedEndHasOneIntrinsicAngularGramOnItsEntireOwnNativeSmoothAngularBodyR4
import C30RTod5EveryActualPositiveMixedReceivingRoomReadsItsOriginalStationaryAngularActionJointlyAtEveryRealTimeInItsRegisteredSmoothAngularBookR3
import C30RTod5TheSameLatePhysicalEndClockPacketsGiveOneRealCompactTruncationBookAndItsMatchedOriginalStationaryProductR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- Both genuine mixed types choose their own Rindler cap angular
metric, exactly the stationary angular generator and no second drift.
The derivative and metric can be read in all true angles of this
terminal packet even when a particular normal origin is absent. -/
theorem c30rTod5_the_original_mixed_terminal_packet_produces_its_actual_positive_screen_and_its_actual_single_stationary_cap_drift
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars Q I}{i:I}
    (packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:packet.cut≤l)
    (mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(ηp:0<η)
    (model:OriginalFiniteTrueAllTimeRindlerAtlas H G κ)
    (event:∀s>l,∀y:C,(N.product (0,packet.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y))):
    letI:ChartedSpace Ω C:=packet.charted
    ∃ A:(j:K)→OriginalCountedPhysicalRindlerPatch H G κ j,
    ∃ X:C30RTod5FixedNativePhysicalTerminalCapAngles C,
      (∀y,X.Γ y=1 ∧ X.Y y=mfderiv RModel PC (fun s=>P.eval s y) 0 (1:ℝ) ∧ X.W y=0) ∧
      (∀j y,mark y∈(A (mark j)).near→
        let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark j)).θ
        X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ y)).bilinearComp
          (mfderiv PC PC θ y) (mfderiv PC PC θ y)) ∧
      ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2):=by
  classical
  letI:ChartedSpace Ω C:=packet.charted
  letI:IsManifold PC ∞ C:=packet.manifold
  obtain ⟨A,_⟩:=model
  have depth:packet.low≤l:=packet.deep.le.trans late
  have smoothP:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2):=
    c30rTod5_the_same_mixed_end_angular_stationary_motion_is_jointly_smooth_at_every_real_time_in_its_literal_registered_angular_model
      N packet.chart packet.low l depth packet.target packet.smooth mark G κ η ηp A event
      (fun z:ℝ×C=>P.eval z.1 z.2) pc (fun r rR p pR=>flight r rR p.1 p.2 pR)
  obtain ⟨γ,positive,read,smoothγ⟩:=
    c30rTod5_the_same_mixed_counted_rim_owns_its_intrinsic_smooth_positive_angular_metric_in_every_genuine_filling_chart
      N packet.chart packet.low l depth packet.target packet.smooth mark G κ A event
  let X:C30RTod5FixedNativePhysicalTerminalCapAngles C:=
    { Γ:=fun _=>1
      γ:=γ
      Y:=fun y=>mfderiv RModel PC (fun s=>P.eval s y) 0 (1:ℝ)
      W:=fun _=>0
      positive:=fun y=>⟨zero_lt_one,positive y⟩
      smooth:=by
        intro V vS vI
        refine ⟨contDiffOn_const,smoothγ V vS vI,?_,?_⟩
        · exact c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart
            P.eval P.zero smoothP V vS vI
        · refine (contDiffOn_const (c:=(0:Ω)) : ContDiffOn ℝ ∞ (fun _ : Ω=>(0:Ω)) V.target).congr ?_
          intro z _
          exact map_zero _ }
  exact ⟨A,X,(fun _=>⟨rfl,rfl,rfl⟩),read,smoothP⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_mixed_terminal_packet_produces_its_actual_positive_screen_and_its_actual_single_stationary_cap_drift
