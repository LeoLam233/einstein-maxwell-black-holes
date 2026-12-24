import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3
import C30RTod5OneActuallyMatchedPositiveGaussianClockKeepsItsOriginalCapAndPaysBothOldAndActivePhysicalTravelInItsNativeAnglesR5
import C30RTod5OneActuallyMatchedExtremeClockHasItsSingleGenuineOldAndActiveSwitchDataWithTheSameDensityAndBothPhysicalAngularColumnsR3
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
theorem c30rTod5_the_actual_positive_gravity_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests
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
        N₀ Qe c e l κ X P (chartAt Ω):=by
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
  refine ⟨X,P,⟨?_,?_⟩⟩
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
theorem c30rTod5_the_actual_degenerate_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    [Finite (edgeComponents R.sectionSet)]
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val]
    [Nonempty ↥c.val][SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)(period:∃a>0,∀y∈c.val,F a y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    ∀(time:M→ℝ)(write:ℝ→↥c.val→M),
      OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut R c D up ch J time write →
      (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)→
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(P:C30RTod5ActualCommonCapAngularPhase X),
      C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=fun i:edgeComponents R.sectionSet=>↥i.val)
        N₀ Qe c e l 0 X P (chartAt Ω):=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  let I:=edgeComponents R.sectionSet
  letI:Fintype (Option I):=Fintype.ofFinite _
  intro J time write physical zero
  let σ:=orientedStationaryTime up 1
  have σ₂:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  obtain ⟨A₀,Γ,W₀,Φ,X,P,xΓ,xγ,xY,xW,ps,event,⟨η,ηp,flight⟩,xe,old,room⟩:=
    c30rTod5_the_same_actual_extreme_clock_and_zero_cut_supply_one_selected_cap_and_all_its_old_and_active_switch_physical_input
      N₀ R c D up T tp period ch u V N model e l time write physical zero
  let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);J (Γ a*r) (t-1/r,a)
  refine ⟨X,P,⟨?_,?_⟩⟩
  · unfold C30RTod5ActualOldInnerPhysicalTravel
    obtain ⟨w,wp,h⟩:=old
    refine ⟨w,wp,?_⟩
    intro s sl sr y k curve
    have kEq:k=P.ang+Real.exp (-s)*P.drift:=if_pos rfl
    have ce:curve=(fun t:ℝ=>(N₀.product (t,e.symm (s,P.action.eval
        (-(P.ang+Real.exp (-s)*P.drift)*t) y))).val):=by
      change (fun t:ℝ=>(N₀.product (t,e.symm (s,P.action.eval (-k*t) y))).val)=_
      rw [kEq]
    change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
    rw [ce]
    exact h s sl sr y
  intro charts angles chartsEq anglesEq
  let Test (j:↥c.val) (B:Set ↥c.val)(w:ℝ):Prop:=
    C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N₀ Qe charts angles c j 0 w X B
  apply c30rTod5_finitely_many_true_receiving_rooms_share_one_positive_width_for_their_actual_active_switches (chartAt Ω) Test
  · intro j B D a b inc ab h
    exact c30rTod5_the_same_actual_cap_switch_test_restricts_only_its_true_receiving_angle_and_its_unused_width
      N₀ Qe charts angles c j 0 a b X B D inc ab h
  · intro j w
    exact c30rTod5_empty_receiving_rooms_have_no_physical_switch_events N₀ Qe charts angles c j 0 w X
  · intro j
    let a:(Σ i:Option I,C30RTod5SharpRimAngle (fun c:I=>↥c.val) i):=⟨some c,j⟩
    letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun c:I=>↥c.val) a.1):=ch
    let θ:OpenPartialHomeomorph ↥c.val Ω:=chartAt Ω j
    have eqθ:angles (some c) j=θ:=congrFun anglesEq j
    have event':∀s>l,∀y,(N₀.product (0,(charts (some c)).symm (s,y))).val=E₀ (Real.exp (-s)) 0 y:=by
      rw [chartsEq];exact event
    let B:=closedBall (θ j) ((A₀ j).d/2)
    have BC:IsCompact B:=isCompact_closedBall _ _
    have bp:0<(A₀ j).d/2:=half_pos (A₀ j).positive.2
    have Benson:B.Nonempty:=⟨θ j,mem_closedBall_self bp.le⟩
    have safety:B⊆ball (θ j) (A₀ j).d:=closedBall_subset_ball (half_lt_self (A₀ j).positive.2)
    obtain ⟨Bt,gc,γc,gpos,γsym,γpos,fields₀,η₀,hw,C₀,hC₀,price,reg⟩:=room j B BC Benson safety
    let g:=Γ∘θ.symm
    let γ:=fun y:Ω=>originalChargedAngularGram (A₀ j).A (chargedGaussianAngleInjection y)
    let W₁:=chargedNativePhysicalDriftVector (A₀ j).A g
    let X₀:=originalChargedScaledCorotatingEvent J j Γ Φ
    let f (β:Ω):Ω:=mfderiv PC PC (θ:↥c.val→Ω) (θ.symm β) (X.Y (θ.symm β))
    have move:=c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
      X D.P σ ps xY θ (contMDiffOn_chart (I:=PC) (x:=j)) (contMDiffOn_chart_symm (I:=PC) (x:=j))
    obtain ⟨w,wp,h⟩:=
      c30rTod5_the_same_fixed_extreme_cap_pays_its_active_closed_switch_using_exactly_both_real_original_angular_drift_columns
        N₀ Qe charts angles a j E₀ X₀ σ η l ηp σ₂ D.P ps.continuous flight event' (xe j)
        B BC Bt g γ W₁ gc γc gpos γsym γpos η₀ C₀ hw hC₀ (fun r hr sign ss y hy=>price r hr sign ss 0 y hy) reg
        (fun y=>congrArg (fun F:OpenPartialHomeomorph ↥c.val Ω=>F y) eqθ)
        (fun β _=>congrArg (fun F:OpenPartialHomeomorph ↥c.val Ω=>F.symm β) eqθ) f move
    let U:Set ↥c.val:=θ.source∩θ ⁻¹' ball (θ j) ((A₀ j).d/2)
    refine ⟨U,θ.continuousOn.isOpen_inter_preimage θ.open_source isOpen_ball,
      ⟨mem_chart_source Ω j,mem_ball_self bp⟩,inter_subset_left,w,wp,?_⟩
    intro cg p φ D' L A R' W F' K d C ε dom read installed scale₀ gp ltW rate lo hi lab ty kap time gap scale fields old terminal v x own sw low high
    have physicalFields:∀ y∈θ.source,θ y∈B →
        F'.Γ a (1,angles (some c) j y)=g (θ y) ∧ F'.γ a (1,angles (some c) j y)=γ (θ y) ∧
        F'.Y a (1,angles (some c) j y)=f (θ y) ∧ F'.W a (1,angles (some c) j y)=σ • W₁ (θ y):=by
      intro y ys hy
      obtain ⟨G₀,γ₀,Y₀,W₁₀⟩:=fields y (eqθ.symm ▸ ys)
      have inv:θ.symm (θ y)=y:=θ.left_inv ys
      simp only [eqθ] at G₀ γ₀ Y₀ W₁₀ ⊢
      obtain ⟨g',γ',w',_⟩:=fields₀ (θ y) hy
      let chart0:OpenPartialHomeomorph ↥c.val Ω:=angles (some c) j
      have eq0:chart0=θ:=eqθ
      change F'.Y a (1,θ y)=mfderiv PC PC (chart0:↥c.val→Ω) y (X.Y y) at Y₀
      change F'.W a (1,θ y)=mfderiv PC PC (chart0:↥c.val→Ω) y (X.W y) at W₁₀
      rw [eq0] at Y₀ W₁₀
      change X.Γ (θ.symm (θ y))=g (θ y) at g'
      change (mfderiv PC PC (θ:↥c.val→Ω) (θ.symm (θ y)) (X.W (θ.symm (θ y))):Ω)=σ • W₁ (θ y) at w'
      rw [inv] at g' w'
      have fb:f (θ y)=(mfderiv PC PC (θ:↥c.val→Ω) y (X.Y y):Ω):=
        congrArg (fun v:↥c.val=>(mfderiv PC PC (θ:↥c.val→Ω) v (X.Y v):Ω)) inv
      exact ⟨G₀.trans g',γ₀.trans γ',Y₀.trans fb.symm,W₁₀.trans w'⟩
    exact h cg p φ D' L A R' W F' W.native dom read installed scale₀ gp ltW rate lo hi lab
      (by simpa [a] using ty) time gap scale physicalFields
      old terminal v x own.1 (ball_subset_closedBall own.2) sw low high

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gravity_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests
#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests
