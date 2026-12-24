import C30RTod5TheFixedOrdinaryGaussianCapTakesItsAngularMetricAndSignedDriftFromTheVerySameOriginalZeroAxisR3
import C30RTod5TheFixedExtremeCapUsesTheOriginalNormalizedDensityBothTrueDriftsAndTheSameChargedHorizonMetricR2
import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2
import C30RSeatEndsTheLiteralFourTerminalModelsOfOneCountedPhysicalExteriorAsReadInTheActualClockAndTheTrueZeroEventsGivenToItsGlobalTimeR2

namespace EMClassification.Tod4
open Set Filter Function Topology WedgeEdge
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- This is the original cap and its one common travel phase for
the given ordinary packet, whether the physically measured gravity
is zero or strictly positive. The original chart equality is used
only to move the original fields, not to rechoose the angle. -/
theorem c30rTod5_one_fixed_original_ordinary_terminal_clock_reads_its_shape_and_its_angular_phase_from_the_very_same_physical_model
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H) (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (c:edgeComponents R.sectionSet)[T2Space ↥c.val][CompactSpace ↥c.val][Nonempty ↥c.val]
    [SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(κn:0≤κ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ)
    {I:Type*}{C:ActualGraphNativeLogClockCollars Q I}{i:I}
    (packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) C i)(same:packet.charted=ch)
    (cut:ℝ→↥c.val→M)
    (ex:κ=0→OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut
      R c D up ch (fun r z=>(if up then H else H.horizonTimeReverse).actualExpBase (V z,r • N z)) packet.time.t cut):
    letI:ChartedSpace Ω ↥c.val:=packet.charted
    ∃ X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,
      Nonempty (C30RTod5ActualCommonCapAngularPhase X) ∧
      (∀y,X.Y y=orientedStationaryTime up 1 • mfderiv RModel PC (fun s=>D.P.eval s y) 0 (1:ℝ)):=by
  let Icap(ch₀:ChartedSpace Ω ↥c.val):Prop:=
    letI:ChartedSpace Ω ↥c.val:=ch₀
    ∃ X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,
      Nonempty (C30RTod5ActualCommonCapAngularPhase X) ∧
      (∀y,X.Y y=orientedStationaryTime up 1 • mfderiv RModel PC (fun s=>D.P.eval s y) 0 (1:ℝ))
  change Icap packet.charted
  apply (congrArg Icap same).mpr
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×↥c.val=>D.P.eval p.1 p.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  by_cases hκ:κ=0
  · obtain ⟨A,owns,g,gs,gp,pde,a₀,neg,bal,Γs,Γp,Γpde,one,ginv,rm,W,Φ,drift,flow,zero,integral,add,inv,gram,period,actual,commun,flight,explicit,jets,tc,read⟩:=ex hκ
    let Γ:↥c.val→ℝ:=fun y=>(-a₀)⁻¹*g y
    obtain ⟨X,hΓ,hγ,hy,hw⟩:=
      c30rTod5_the_actual_extreme_cap_coordinates_read_its_own_normalized_gamma_metric_and_both_signed_physical_drifts
        A owns Γ Γs Γp Γpde D.P ps W Φ flow zero integral up
    have w(y:↥c.val):X.W y=orientedStationaryTime up 1 • mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ):=by
      have c0: (mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ):Ω)=W y:=by
        have h:=DFunLike.congr_fun (integral y 0).mfderiv (1:ℝ)
        change mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at h
        rw [one_smul,zero y] at h
        exact h
      rw [hw,c0]
    have phase:=c30rTod5_the_two_actual_cap_drift_fields_of_a_charged_extreme_end_supply_one_joint_physical_angular_phase
      X D.P.eval (fun s y=>Φ (y,s)) (orientedStationaryTime up 1) hy w
    refine ⟨X,phase ?_,hy⟩
    rcases commun.2.2 with trivial|⟨a,b,Z,active,addZ,zeroZ,smoothZ,isom,periodZ,onZ,generators⟩
    · exact Or.inl trivial
    · exact Or.inr ⟨a,b,Z,addZ,zeroZ,smoothZ,generators⟩
  · obtain ⟨X,const,gram,hy,hw⟩:=
     c30rTod5_the_fixed_actual_ordinary_gaussian_produces_the_exact_original_rindler_cap_angular_fields
       R c D up T κ ch u V N model
    exact ⟨X,⟨C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction X D.P ps (orientedStationaryTime up 1) hy hw⟩,hy⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_original_ordinary_terminal_clock_reads_its_shape_and_its_angular_phase_from_the_very_same_physical_model
