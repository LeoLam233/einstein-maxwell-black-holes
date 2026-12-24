import C30RSeatEndsTheSameActualExtremeTerminalUsesOneFiniteFamilyOfItsPhysicalGaussianLaunchAnglesForBothPowerBarriersAndAllFourMetricDerivativesOverEveryStationaryTimeR2
import C30RSeatEndsTheSameUncutExtremeEndRetainsBothTruePowerGraphCurvatureSignsAtAllStationaryTimesOnOneFiniteAtlasOfItsOriginalLaunchAnglesAndEverySufficientlySmallIntrinsicRadius
import C30RSeatEndsTheActualExtremeTravelCapKeepsTheFullOriginalNormalizedChargedModelAndBothTrueAngularMotionsOnItsOwnGaussianAndAngularScreen
import C30RTod5BothRealCapDriftsPayTheirOwnAngularVolumeCancellationInEachSameSelectedReceivingChart
import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3
import C30RTod5OneActuallyMatchedExtremeClockHasItsSingleGenuineOldAndActiveSwitchDataWithTheSameDensityAndBothPhysicalAngularColumnsR7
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

open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open MeasureTheory
def OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms
 (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(ch:ChartedSpace Ω ↥c.val)(j:ℝ→ℝ×↥c.val→M)(J₀:ℝ→↥c.val→M):
 letI:=ch; C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val→Prop:=
 letI:=ch
 fun X=>
 ∃hm:IsManifold PC ∞ ↥c.val, letI:=hm
 ∃(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
 OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D j J₀ ch A Γ W Φ ∧
 X.Γ=Γ ∧ X.γ=actualOriginalChargedTangentGramCLM A ∧
 (∀y,X.Y y=orientedStationaryTime up 1 • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ)) ∧
 (∀y,X.W y=orientedStationaryTime up 1 • W y) ∧ ∃horizon:↥c.val→ℝ×ℝ×ℝ,
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(N₀.electric m,N₀.magnetic m,N₀.twist m)) atTop (𝓝 (horizon y))) ∧
 ∀p∈Ioo (0:ℝ) 1,∀L>0,
 let a:=fun k:↥c.val=>chartAt Ω k
 let live:=fun k:↥c.val=>Metric.ball (a k k) (A k).d
 let K:=fun U:Set Ω=>Icc (1/2:ℝ) 1 ×ˢU
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a (fun _=>univ) live
  (fun k U d m=>OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Qe R c k j Γ Φ D.P up A horizon (K U) d p L m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Qe R c k j Γ Φ D.P up A horizon (K U) d B) ∧
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a (fun _=>univ) live
  (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)) (K U) p L d m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Qe R c k j Γ Φ D.P up A horizon (K U) d B)

set_option maxHeartbeats 0 in
theorem c30r_one_actual_extreme_end_keeps_the_same_causal_cap_and_exact_physical_fields_on_which_the_true_old_and_installed_barriers_and_the_full_first_jet_are_paid
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    [Finite (edgeComponents R.sectionSet)]
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val]
    [Nonempty ↥c.val][SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)(period:∃a>0,∀y∈c.val,F a y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    ∀(time:M→ℝ)(write:ℝ→↥c.val→M),
      OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut R c D up ch J time write →
      (∃tr:↥c.val→ℝ×ℝ×ℝ,∀y,Tendsto (fun s:ℝ=>let m:=write s y;(N₀.electric m,N₀.magnetic m,N₀.twist m)) atTop (𝓝 (tr y)))→
      (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)→
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(P:C30RTod5ActualCommonCapAngularPhase X),
      C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=fun i:edgeComponents R.sectionSet=>↥i.val)
        N₀ Qe c e l 0 X P (chartAt Ω) ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X ∧
      OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N₀ Qe R c D up ch J write X:=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  let I:=edgeComponents R.sectionSet
  letI:Fintype (Option I):=Fintype.ofFinite _
  intro J time write physical horizon zero
  obtain ⟨tr,trLim⟩:=horizon
  let σ:=orientedStationaryTime up 1
  have σ₂:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  obtain ⟨A₀,Γ,W₀,Φ,X,P,complete,xΓ,xγ,xY,xW,ps,ΓP,gP,ΓW,gW,φS,φ₀,φadd,φcol,event,⟨η,ηp,flight⟩,xe,old,room⟩:=
    c30r_the_same_extreme_material_clock_selects_its_actual_travel_cap_together_with_the_identical_charged_screen_density_flow_and_normalized_physical_metric
      N₀ R c D up T tp period ch u V N model e l time write physical zero
  let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);J (Γ a*r) (t-1/r,a)
  let Wflow:StationaryFlow ↥c.val:=
    ⟨fun t y=>Φ (y,t),φ₀,fun a b y=>by
      change Φ (y,a+b)=Φ (Φ (y,b),a)
      rw [add_comm]
      exact φadd y b a⟩
  have ws:ContMDiff (RModel.prod PC) PC ∞ (fun q:ℝ×↥c.val=>Wflow.eval q.1 q.2):=
    φS.comp (contMDiff_snd.prodMk contMDiff_fst)
  have cW:C30RTod5CapActionPreservesItsLiteralShape X Wflow:=⟨ΓW,gW⟩
  have cP:C30RTod5CapActionPreservesItsLiteralShape X D.P:=⟨ΓP,gP⟩
  have ic:=c30rTod5_the_two_actual_intrinsic_shape_isometries_of_one_cap_pay_both_physical_angular_divergences
    X D.P Wflow σ σ ps ws xY φcol cP cW
  obtain ⟨owns,gs,pos,pde,fixed,invP,rad,drift,smooth,init,icv,add,inv,gram,per,actual,comm,wr⟩:=complete
  have gRead:∀ᶠ s:ℝ in atTop,∀y,write s y=J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)):=Eventually.of_forall wr
  have active:=the_same_genuine_extreme_terminal_has_one_finite_angular_launch_family_and_uniform_physical_barrier_and_jet_constants_for_all_its_original_stationary_times N₀ Qe qa qb qψ R c up period T tp D ch u V N model cycles A₀ owns Γ gs pos pde rad W₀ Φ drift smooth init icv add inv gram per invP comm actual write tr gRead trLim
  have raw:=the_same_actual_extreme_Gaussian_pays_uniform_retained_power_graph_pressures_and_both_curvature_prices_on_one_finite_angular_domain_family_at_all_its_own_small_scales_and_unbounded_times N₀ Qe qa qb qψ R c up period T tp D ch u V N model cycles A₀ owns Γ gs pos pde rad W₀ Φ drift smooth init icv add inv gram per invP comm actual write tr gRead trLim
  refine ⟨X,P,⟨?_,?_⟩,ic,⟨model.2.1,A₀,Γ,W₀,Φ,⟨owns,gs,pos,pde,fixed,invP,rad,drift,smooth,init,icv,add,inv,gram,per,actual,comm,wr⟩,xΓ,xγ,xY,xW,tr,trLim,fun p hp b hb=>⟨active p hp b hb,raw p hp b hb⟩⟩⟩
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
#print axioms EMClassification.Tod4.c30r_one_actual_extreme_end_keeps_the_same_causal_cap_and_exact_physical_fields_on_which_the_true_old_and_installed_barriers_and_the_full_first_jet_are_paid
