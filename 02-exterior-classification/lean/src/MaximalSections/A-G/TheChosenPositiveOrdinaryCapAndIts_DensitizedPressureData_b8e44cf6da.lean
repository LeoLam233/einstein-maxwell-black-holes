import C30RTod5BothRealCapDriftsPayTheirOwnAngularVolumeCancellationInEachSameSelectedReceivingChart
import C30RSeatEndsTheActualPhysicalOrdinaryScreenReadAtTheZeroAffineSectionIsInvariantUnderTheWholeStationaryActionOfItsOwnNormalizedGaussianReference
import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3
import C30RTod5OneActuallyMatchedPositiveGaussianClockKeepsItsOriginalCapAndPaysBothOldAndActivePhysicalTravelInItsNativeAnglesR5
import C30RTod5TheOneSignedOriginalAngularActionWritesItsTrueTimeColumnInAnyOneActualFixedCapAngleR3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
theorem c30rTod5_the_actual_positive_gravity_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests_and_its_pure_cap_angular_cancellation
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    [Finite (edgeComponents R.sectionSet)]
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
    (e₀ e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    ∀(time:M→ℝ)(write:ℝ→↥c.val→M),
    OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c e₀ up κ T ch J time write →
    (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)→
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(P:C30RTod5ActualCommonCapAngularPhase X),
      C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=fun i:edgeComponents R.sectionSet=>↥i.val)
        N₀ Qe c e l κ X P (chartAt Ω) ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X:=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  let I:=edgeComponents R.sectionSet
  letI:Fintype (Option I):=Fintype.ofFinite _
  intro J time write physical zero
  let σ:=orientedStationaryTime up 1
  have σ₂:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  obtain ⟨X,P,xΓ,xγ,pP,pang,pdr,xY,xW,ps,event,⟨η,ηp,flight⟩,old,room⟩:=
    c30rTod5_the_same_actual_positive_gravity_clock_and_its_zero_cut_supply_its_one_original_cap_and_both_travel_inputs
      N₀ R c D up T κ tp kp ch u V N model e₀ e l time write physical zero
  have keep:C30RTod5CapActionPreservesItsLiteralShape X D.P:=by
    refine ⟨fun s y=>by simp only [xΓ],?_⟩
    intro s y v w
    rw [xγ]
    exact the_screen_of_the_actual_normalized_ordinary_Gaussian_model_is_preserved_at_every_time_by_its_own_stationary_action_without_a_separate_angular_isometry_assumption R c up T D ch u V N κ model s y v w
  have ic:=c30rTod5_the_actual_one_action_of_a_positive_gravity_cap_also_pays_the_exact_vanishing_second_flux
    X D.P σ ps xY xW keep
  refine ⟨X,P,⟨?_,?_⟩,ic⟩
  · unfold C30RTod5ActualOldInnerPhysicalTravel
    obtain ⟨w,wp,h⟩:=old
    refine ⟨w,wp,?_⟩
    intro s sl sr y k curve
    have kEq:k=P.ang:=if_neg kp.ne'
    have ce:curve=(fun t:ℝ=>(N₀.product (t,e.symm (s,P.action.eval (-(P.ang*t)) y))).val):=by
      change (fun t:ℝ=>(N₀.product (t,e.symm (s,P.action.eval (-k*t) y))).val)=_
      simp only [kEq,neg_mul]
    change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
    rw [ce]
    exact h s sl sr y
  intro charts angles chartsEq anglesEq
  let Test (j:↥c.val) (B:Set ↥c.val)(w:ℝ):Prop:=
    C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N₀ Qe charts angles c j κ w X B
  apply c30rTod5_finitely_many_true_receiving_rooms_share_one_positive_width_for_their_actual_active_switches (chartAt Ω) Test
  · intro j B D a b inc ab h
    exact c30rTod5_the_same_actual_cap_switch_test_restricts_only_its_true_receiving_angle_and_its_unused_width
      N₀ Qe charts angles c j κ a b X B D inc ab h
  · intro j w
    exact c30rTod5_empty_receiving_rooms_have_no_physical_switch_events N₀ Qe charts angles c j κ w X
  · intro j
    let a:(Σ i:Option I,C30RTod5SharpRimAngle (fun c:I=>↥c.val) i):=⟨some c,j⟩
    letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun c:I=>↥c.val) a.1):=ch
    let θ:OpenPartialHomeomorph ↥c.val Ω:=chartAt Ω j
    have eqθ:angles (some c) j=θ:=congrFun anglesEq j
    have event':∀s>l,∀y,(N₀.product (0,(charts (some c)).symm (s,y))).val=
        J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=by rw [chartsEq];exact event
    obtain ⟨O,Oo,center,ot,δ,dp,field,reg,symm,pos,screen,move⟩:=room j
    let X₀ (z:ℝ×ℝ×Ω):M:=J z.1 (z.2.1,θ.symm z.2.2)
    let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ θ
    let f (β:Ω):Ω:=mfderiv PC PC (θ:↥c.val→Ω) (θ.symm β) (X.Y (θ.symm β))
    obtain ⟨b,bp,bO,w,wp,h⟩:=
      c30rTod5_the_same_fixed_ordinary_positive_cap_pays_the_full_active_switch_on_one_original_angle_neighborhood
        N₀ Qe charts angles a j J κ T (orientedStationaryTime up T) σ δ η l kp tp dp ηp σ₂ D.P ps.continuous
        flight event' O Oo center ot X₀ (fun _=>rfl) field γ reg.continuousOn symm pos screen
        (fun y=>congrArg (fun F:OpenPartialHomeomorph ↥c.val Ω=>F y) eqθ)
        (fun β _=>congrArg (fun F:OpenPartialHomeomorph ↥c.val Ω=>F.symm β) eqθ)
        f move
    let U:Set ↥c.val:=θ.source∩θ ⁻¹' ball (θ j) b
    refine ⟨U,θ.continuousOn.isOpen_inter_preimage θ.open_source isOpen_ball,
      ⟨mem_chart_source Ω j,mem_ball_self bp⟩,inter_subset_left,w,wp,?_⟩
    intro cg p φ D' L A R' W F' K d C ε dom read installed g gp ltW rate lo hi lab ty kap time gap scale fields old terminal v x own sw low high
    have physicalFields:∀ y∈θ.source,θ y∈ball (θ j) b →
        F'.Γ a (1,angles (some c) j y)=1 ∧ F'.γ a (1,angles (some c) j y)=γ (θ y) ∧
        F'.Y a (1,angles (some c) j y)=f (θ y) ∧ F'.W a (1,angles (some c) j y)=0:=by
      intro y ys _
      obtain ⟨G₀,γ₀,Y₀,W₀⟩:=fields y (eqθ.symm ▸ ys)
      have wp:(X.W y:Ω)=(0:Ω):=xW y
      simp only [eqθ] at G₀ γ₀ Y₀ W₀ ⊢
      let chart0:OpenPartialHomeomorph ↥c.val Ω:=angles (some c) j
      have eq0:chart0=θ:=eqθ
      change F'.Y a (1,θ y)=mfderiv PC PC (chart0:↥c.val→Ω) y (X.Y y) at Y₀
      change F'.W a (1,θ y)=mfderiv PC PC (chart0:↥c.val→Ω) y (X.W y) at W₀
      rw [eq0] at Y₀ W₀
      have fb:f (θ y)=(mfderiv PC PC (θ:↥c.val→Ω) y (X.Y y):Ω):=
        congrArg (fun v:↥c.val=>(mfderiv PC PC (θ:↥c.val→Ω) v (X.Y v):Ω)) (θ.left_inv ys)
      exact ⟨G₀.trans (congrFun xΓ y),γ₀,Y₀.trans fb.symm,by simpa only [wp,map_zero] using W₀⟩
    exact h cg p φ D' L A R' W F' W.native dom read installed g gp ltW rate lo hi lab
      (by simpa only [kp.ne',if_false] using ty) kap time gap scale physicalFields
      old terminal v x own.1 own.2 sw low high

set_option maxHeartbeats 0 in
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gravity_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests_and_its_pure_cap_angular_cancellation
