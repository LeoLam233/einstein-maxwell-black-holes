import C30RTod5OneActualMixedRimPaysItsMatchingCapItsEveryReceivingAngleAndItsOwnPhysicalTimeDirectionBeforeTheFillingR3
import C30RTod5TheActualMixedRindlerCapScreenIsExactlyThePhysicalLimitOfTheSameOriginalPositiveRowsInItsOwnInstalledAnglesR5
import C30RTod5BothCountedMixedTypesSupplyTheirOwnIntrinsicRindlerCapDataAtTheirVerySameActualTemporalZeroSectionR2
import C30RTod5TheOriginalStationaryActionAndTheSamePhysicalCapAngleGiveItsLiteralJointDerivativeAndItsActualTimeGenerator
import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2

import C30RTod5TheActualMixedAngularRoomHasUniformlyTimelikeOriginalTravelBeforeAnyCofinalCutIsPlacedR3
import C30RTod5TheActualCompactClockZeroAngleHasOneFiniteChoiceOfCompactReceivingSubroomsAndOneWidthForItsOwnPhysicalConditions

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

/-- Choose one cap and only its actual horizon fields before any cutoff.
Its receiving angles are restrictions of the very same physical
Rindler rooms; the two transition derivatives and the exact written
positive screen and phase all refer to that one choice. -/
theorem c30rTod5_the_actual_mixed_rim_installs_its_one_native_cap_with_a_finite_positive_width_for_its_unchanged_timelike_original_travel
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K][CompactSpace C]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(kp:0<κ)(ηp:0<η)
    (model:OriginalFiniteTrueAllTimeRindlerAtlas H G κ)
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
        H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y))):
    letI:ChartedSpace Ω C:=W.charted
    ∃ (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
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
            fderiv ℝ move (0,θ j y) (1,0)=mfderiv PC PC (θ j) y (X.Y y):=by
  classical
  letI:ChartedSpace Ω C:=W.charted
  obtain ⟨A,X,phase,θ,ph,phA,phW,Γ,read⟩:=
    c30rTod5_the_actual_mixed_rim_owns_one_pre_cut_cap_with_its_own_true_receiving_angles_positive_angular_rows_and_travel_phase
      adm N W l late mark G κ η kp ηp model event P pc flight
  let test (y:C)(r:ℝ):Prop:=
    let c(t:ℝ):M:=H.flow.eval t (G ((r,r),mark (P.eval (-t) y)))
    H.g (c 0) (velocity c 0) (velocity c 0)<0
  have localPrice(j:C)(U:Set C)(Uc:IsCompact U)(Us:U⊆(θ j).source):
      ∃w>0,∀y∈U,∀r∈Ioo (0:ℝ) w,test y r:=by
    let F:=mark '' U
    have Fc:IsCompact F:=Uc.image mark.continuous
    have sub:F⊆(A (mark j)).near:=by
      rintro _ ⟨y,yE,rfl⟩
      have z:=Us yE
      rwa [(read j).1] at z
    have der:∀q∈F,DifferentiableAt ℝ ((A q).θ∘(A (mark j)).θ.symm:Ω→Ω) ((A (mark j)).θ q):=by
      rintro _ ⟨y,yE,rfl⟩
      have data:=(read j).2.2.2.2.2.2 y (Us yE)
      simpa only [(read j).2.2.1] using data.2.2.1
    have gp:∀q∈F,∀v:Ω,v≠0→0<c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g ((A (mark j)).θ q) v v:=by
      rintro _ ⟨y,yE,rfl⟩
      have data:=(read j).2.2.2.2.2.2 y (Us yE)
      simpa only [(read j).2.2.1] using data.2.1
    obtain ⟨w,wp,_,pay⟩:=c30rTod5_the_actual_mixed_corotating_original_band_has_its_true_timelike_velocity_on_one_uniform_depth_before_cutting
      mark G κ η kp ηp P flight A (mark j) F Fc sub der gp
    exact ⟨w,wp,fun y ye r R=>(pay y ⟨y,ye,rfl⟩ r R).2⟩
  obtain ⟨F,K₀,d,dp,compact,covers,raw⟩:=
    c30rTod5_the_actual_angle_cover_uses_one_positive_width_and_only_compact_receiving_subrooms θ
      (fun j=>(read j).2.1) (fun _=>test) localPrice
  refine ⟨A,X,phase,θ,F,K₀,d,ph,phA,phW,Γ,dp,covers,compact,?_,read⟩
  intro s sl rs y C₀
  obtain ⟨j,hj,ky⟩:=covers y
  have eq:C₀=(fun t:ℝ=>H.flow.eval t (G ((Real.exp (-s),Real.exp (-s)),mark (P.eval (-t) y)))):=by
    funext t
    change (N.product (t,W.chart.symm (s,phase.action.eval (-(phase.ang*t)) y))).val=_
    rw [phA,one_mul,ph,N.flow,event s sl]
  rw [eq]
  exact raw j hj y ky (Real.exp (-s)) ⟨Real.exp_pos _,rs⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_rim_installs_its_one_native_cap_with_a_finite_positive_width_for_its_unchanged_timelike_original_travel
