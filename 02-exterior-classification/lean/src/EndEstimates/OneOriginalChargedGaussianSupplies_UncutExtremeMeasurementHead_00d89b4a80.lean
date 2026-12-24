import C30RTod6TheOneActualExtremalFixedAlphaWriterAndItsOwnCanonicalCapCarryAllSubcriticalComparisonPowersWithoutAnotherChoiceOfHorizonFields
import C30RTod6EachFrechetJetOfTheSameScaledExtremeMetricHasItsOriginalLinearErrorUniformInTimeAndTheClosedErnstParameter
import C30RTod6TheGenuineFixedAlphaCoordinateChangeTransportsEveryOrderOfTheActualExtremeMetricRemainderAtItsOwnOriginalRateR2
import C30RTod5TheSameActualChargedExtremeMetricOnEveryPositiveRatioPaysItsFullJointScaleAndParameterTwoJetAndTemporalReservesR3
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
local notation "I₃" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
/-- The written measurement head and the Gaussian tensor are from the same
normalized original model, including its outer time hand and its original
charged horizon screen, not a second chart selected after taking the limit. -/
def C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)
 (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(ch:ChartedSpace Ω ↥i.val)(l:ℝ):
 letI:=ch
 C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l→Prop:=
 letI:=ch
 fun B=>∃T:ℝ,∃u:↥i.val→ℝ,∃V:ℝ×↥i.val→M,∃ν:(w:ℝ×↥i.val)→TVec (V w),
   0<T ∧ (∀y∈i.val,P T y=y) ∧
   ActualNativeCofinalNormalizedChargedGaussianModel R P i B.up T ch D.P u V ν 0 ∧
   let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if B.up then H else H.horizonTimeReverse).actualExpBase (V y,r • ν y)
   ∃A:(y:↥i.val)→OriginalNativeChargedHorizonRoom H J y,
    B.J=J ∧ OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R i D J J₀ ch A B.Γ B.W B.Φ

set_option maxHeartbeats 0 in
/-- The same original charged cap and actual Ernst trace pay every spacetime jet on a true fixed-alpha buffer chosen before the small physical scale. -/
theorem c30rTod6_the_actual_counted_original_extreme_cap_keeps_all_its_genuine_charged_Gaussian_and_horizon_screen_readers_on_the_same_all_jet_measurement_head
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (nA:N.electric=adm.electric)(nB:N.magnetic=adm.magnetic)(nΨ:N.twist=adm.twist)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[T2Space ↥i.val][CompactSpace ↥i.val][Nonempty ↥i.val][PreconnectedSpace ↥i.val]
    [SecondCountableTopology ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(l:ℝ)
    (trace:↥i.val→ℝ×ℝ×ℝ)
    (limits:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (trace y)))
    (zero:∀z>l,∀y,(N.product (0,U.chart.symm (z,y))).val=J₀ z y)
    (positive:∀s∈Icc (0:ℝ) 1,∀x∈H.outside,0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x):
    letI:=U.charted
    letI:IsManifold I₂ ∞ ↥i.val:=U.manifold
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted 0 X phase θ→
    (∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)→
    ∃ B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe U.chart D.P l,
      θ=chartAt Ω ∧
      C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D U.chart J₀ U.charted l B ∧
      ∀j:↥i.val,let a:=chartAt Ω j
        let p:=c30rTod5ExtremeRatioOneSpatialFoot (a j)
        let z:=actualAxisRepack.symm (0,p)
        let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a B.Φ (-1)
        let X₀:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
        let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X₀ ε∘Ψ) (c30rGlobalSharpTensor Qe 0)
        ∃O:Opens E,z∈O ∧ ∃δ>0,∀k:ℕ,∀a b:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀q∈O,
          ‖iteratedFDeriv ℝ k (fun y=>G ε y a b) q‖≤C:=by
  classical
  letI:=U.charted
  letI:IsManifold I₂ ∞ ↥i.val:=U.manifold
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro X phase θ choice cycles
  obtain ⟨up,T,u,V,n,model,tp,per,theta,packet⟩:=
    c30rTod5_the_selected_zero_gravity_cap_returns_its_same_actual_original_normalized_model_without_dropping_its_physical_packet
      adm N Qe R P i D old U raw J₀ l X phase θ choice
  let J:=fun (r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • n w)
  let σ:=orientedStationaryTime up 1
  have plate:=packet
  obtain ⟨_,A,Γ,W,Φ,complete,xΓ,xγ,xY,xW,horizon,horizonLimit,powers⟩:=plate
  have motion:=model
  obtain ⟨_,_,_,_,_,_,_,_,rS,_,_,_,_,_,_,_,_,_,η,ηp,originalFlight⟩:=motion
  have angular:=complete
  obtain ⟨Arooms,gs,gp,pde,_,iP,rad,wr,φS,φ₀,wI,φa,iΦ,gram,perΦ,actual,comm,write⟩:=angular
  obtain ⟨R₀,R₀bound⟩:=(isCompact_range gs.continuous).bddAbove
  let R₁:=max R₀ 0+1
  have R₁p:0<R₁:=by dsimp only [R₁];positivity
  have Γbound(y:↥i.val):0<Γ y ∧ Γ y≤R₁:=⟨gp y,
     (R₀bound (mem_range_self y)).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))⟩
  have flight:∀r∈Ioo (0:ℝ) η,∀w:ℝ×↥i.val,∀t:ℝ,
      H.flow.eval t (J r w)=J r (w.1+σ*t,D.P.eval (σ*t) w.2):=by
    intro r rp w t
    have r₀:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ηp).trans rp.1,rp.2⟩
    have ht:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
    have line:J r (w.1+σ*t,D.P.eval (σ*t) w.2)=H.flow.eval (orientedStationaryTime up (σ*t)) (J r w):=
      (originalFlight r r₀ w).2.1 (σ*t)
    exact (congrArg (fun t:ℝ=>H.flow.eval t (J r w)) ht).symm.trans line.symm
  have zeroWrite(z:ℝ)(hz:z>l)(y:↥i.val):(N.product (0,U.chart.symm (z,y))).val=
      J (Γ y*Real.exp (-z)) (-Real.exp z,Φ (y,z)):=(zero z hz y).trans (write z y)
  obtain ⟨d₀,d₀p,travel⟩:=
    c30rTod5_the_original_charged_extreme_cap_has_one_unscaled_timelike_contact_room_at_all_parameters_and_all_true_times
      adm Qe aQ bQ ψQ R i up T tp ⟨T,tp,per⟩ D U.charted u V n model cycles J₀ trace limits
      A Γ W Φ complete (Eventually.of_forall write)
  have rooms:=
    c30rTod5_one_original_charged_extreme_angular_room_has_a_true_buffered_fixed_alpha_spacetime_room_with_uniform_metric_and_comparison_cube_root_through_zero
      adm Qe aQ bQ ψQ R i up T tp ⟨T,tp,per⟩ D U.charted u V n model cycles J₀ trace limits positive A Γ W Φ complete
      (Eventually.of_forall write)
  let Tα (i:↥i.val)(ε:ℝ)(w:E):E:=
    let a:=chartAt Ω i
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-(-1:ℝ))
    let gen:=fun t:Ω=>fderiv ℝ (fun w:ℝ×Ω=>a (D.P.eval (orientedStationaryTime up w.1) (a.symm w.2))) (0,t) (1,0)
    let v:=Ψ w
    fderiv ℝ Ψi v ((ε*σ) • eAxis 0+
      (gen (chargedGaussianAngleProjection v)).1 • eAxis 2+(gen (chargedGaussianAngleProjection v)).2 • eAxis 3)
  let d:=min d₀ (η/R₁)
  have dp:0<d:=lt_min d₀p (div_pos ηp R₁p)
  have le:d*R₁≤η:=(le_div_iff₀ R₁p).mp (min_le_right _ _)
  let B : C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe U.chart D.P l:=
    {up:=up,J:=J,Γ:=Γ,Φ:=Φ,W:=W,T:=Tα,η:=η,d:=d,R:=R₁,ηp:=ηp,dp:=dp,Rp:=R₁p,accepted:=le,
     rS:=rS,φS:=φS,φ₀:=φ₀,φa:=φa,drift:=wI,boundΓ:=Γbound,invP:=iP,invΦ:=iΦ,commute:=comm,
     inverseAngle:=fun y=>contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=y),
     flight:=flight,event:=zeroWrite,travel:=fun s ss r hr=>travel s ss r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩,
     raw:=by
       intro X' G' j a p
       obtain ⟨O,d₁,L₀,L₁,ν,l₁,m,B₁,H₁,d₁p,L₀p,L₁p,νp,l₁p,mp,B₁p,H₁p,pO,Oo,_,_,paid⟩:=rooms j
       exact ⟨O,d₁,L₀,L₁,ν,l₁,m,B₁,H₁,d₁p,L₀p,L₁p,νp,l₁p,mp,B₁p,H₁p,pO,Oo,
         fun ε he=>⟨(paid ε he).2.2.1,(paid ε he).2.2.2⟩⟩ }
  refine ⟨B,theta,?_,?_⟩
  · exact ⟨T,u,V,n,tp,per,model,A,rfl,complete⟩
  have allJets:=C30RSeatEnds.c30rTod6_the_whole_original_corotating_extreme_metric_remainder_is_linearly_small_in_every_true_frechet_jet_on_each_material_annulus_uniform_in_time_and_closed_parameter
    adm Qe aQ bQ ψQ R i up ⟨T,tp,per⟩ T tp D U.charted u V n model cycles A Arooms Γ gs gp pde rad W Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ trace (Eventually.of_forall write) limits
  have rawPrice:=C30RSeatEnds.c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
    adm Qe aQ bQ ψQ R i up ⟨T,tp,per⟩ T tp D U.charted u V n model cycles A Arooms Γ gs gp pde rad W Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ trace (Eventually.of_forall write) limits
  obtain ⟨_,_,_,words⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
    adm Qe aQ bQ ψQ R i up ⟨T,tp,per⟩ T tp D U.charted u V n model cycles A Arooms Γ gs gp pde rad W Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ trace write limits
  intro j a p z Ψ X₀ G
  have ai:j∈a.source:=mem_chart_source Ω j
  have aS:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=j)
  have aiS:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=j)
  let ρ:=(A j).d/2
  have ρp:0<ρ:=half_pos (A j).positive.2
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let Uraw:=π ⁻¹' (Ioo (1/2:ℝ) 2×ˢball (a j) ρ)
  let Kraw:=Icc (1/2:ℝ) 2×ˢclosedBall (a j) ρ
  have Uo:IsOpen Uraw:=(isOpen_Ioo.prod isOpen_ball).preimage π.continuous
  have Kc:IsCompact Kraw:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have Ksub:Kraw⊆Ioi (0:ℝ)×ˢball (a j) (A j).d:=by
    intro w h
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1.1,closedBall_subset_ball (half_lt_self (A j).positive.2) h.2⟩
  have KU:Uraw⊆π ⁻¹' Kraw:=fun z h=>⟨Ioo_subset_Icc_self h.1,ball_subset_closedBall h.2⟩
  obtain ⟨r,rp,kr,Kpc,Lc,LU,φU,pW,_,_⟩:=c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image a Φ φS aS aiS φ₀ φa j ai ρ ρp
  let L:=Ψ '' closedBall z r
  let WW:=ball z r
  let KK:=closedBall z (r/2)
  have it:KK⊆WW:=closedBall_subset_ball (half_lt_self rp)
  have into:MapsTo Ψ KK L:=fun q hq=>mem_image_of_mem _ (closedBall_subset_closedBall (half_le_self rp.le) hq)
  obtain ⟨ηd,ηdp,ν,νp,l₁,l₁p,m,mp,Z,Zp,rawData⟩:=rawPrice j Kraw Kc Ksub
  obtain ⟨ηj,ηjp,slopePrice⟩:=allJets j Kraw Kc Ksub
  obtain ⟨ηs,ηsp,regular⟩:=words j Kraw Kc Ksub
  let δ:=min 1 (min ηj ηd)
  have δp:0<δ:=lt_min one_pos (lt_min ηjp ηdp)
  let Id:=Ioo (0:ℝ) δ
  have id1(t:Id):t.val≤1:=t.property.2.le.trans (min_le_left _ _)
  have idJ(t:Id):t.val∈Ioo (0:ℝ) ηj:=⟨t.property.1,t.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have idD(t:Id):t.val∈Ioo (0:ℝ) ηd:=⟨t.property.1,t.property.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let rawG:=fun (t:Id) => restMassActualNativeSpacetimeTensorPull (X₀ t.val) (c30rGlobalSharpTensor Qe 0)
  let rawLim:=originalSharpExtremePhysicalLimit A Γ trace D.P.eval up j 0
  have h0:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have refC(a₁ b₁:Ix4):ContDiffOn ℝ ∞ (fun w=>rawLim w a₁ b₁) Uraw:=by
    obtain ⟨c,cp,good⟩:=regular a₁ b₁ []
    intro w wh
    exact ((good (ηs/2) ⟨half_pos ηsp,half_lt_self ηsp⟩ 0 h0 w (KU wh)).2.2).contDiffWithinAt
  have written(t:Id)(a₁ b₁:Ix4):ContDiffOn ℝ ∞ (fun w=>rawG t w a₁ b₁) Uraw:=by
    intro w wh
    exact ((rawData t.val (idD t) 0 h0 w (KU wh)).2.2.2 a₁ b₁).1.contDiffWithinAt
  have unit(t:Id)(w:E)(wh:w∈Uraw):IsUnit (rawG t w).det:=
    isUnit_iff_ne_zero.mpr (((rawData t.val (idD t) 0 h0 w (KU wh)).1.trans_lt (neg_lt_zero.mpr νp)).ne)
  have absolute(a₁ b₁:Ix4)(k:ℕ):∃C≥0,∀t:Id,∀w∈L,‖iteratedFDeriv ℝ k (fun y=>rawG t y a₁ b₁) w‖≤C:=by
    obtain ⟨a,ap,err⟩:=slopePrice a₁ b₁ k
    obtain ⟨c,hc⟩:=Lc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv (refC a₁ b₁) Uo (by simp : (k:ℕ∞ω)≤∞)).norm.mono LU)
    refine ⟨a+max 0 c,add_nonneg ap (le_max_left _ _),?_⟩
    intro t w wh
    let u₁:=fun y=>rawG t y a₁ b₁
    let u₂:=fun y=>rawLim y a₁ b₁
    have reg₁:ContDiffAt ℝ k u₁ w:=((written t a₁ b₁).contDiffAt (Uo.mem_nhds (LU wh))).of_le (by simp)
    have reg₂:ContDiffAt ℝ k u₂ w:=((refC a₁ b₁).contDiffAt (Uo.mem_nhds (LU wh))).of_le (by simp)
    have residual:‖iteratedFDeriv ℝ k (u₁-u₂) w‖≤a*t.val:=err t.val (idJ t) 0 h0 w (KU (LU wh))
    rw [iteratedFDeriv_sub_apply reg₁ reg₂] at residual
    calc
      _=‖(iteratedFDeriv ℝ k u₁ w-iteratedFDeriv ℝ k u₂ w)+iteratedFDeriv ℝ k u₂ w‖:=by rw [sub_add_cancel]
      _≤_:= (norm_add_le _ _).trans (add_le_add (residual.trans (mul_le_of_le_one_right ap (id1 t))) ((hc (mem_image_of_mem _ wh)).trans (le_max_right _ _)))
  have native:=c30rTod6_the_real_fixed_alpha_change_preserves_the_full_linear_extreme_metric_remainder_in_every_order_in_its_own_yet_unrescaled_angular_room
     (fun _:Id=>c30rGlobalSharpTensor Qe 0) (fun t:Id=>X₀ t.val) (fun _ _=>0)
     a Φ (-1) φS aS aiS φ₀ φa WW Uraw KK L isOpen_ball Uo (isCompact_closedBall _ _) it (fun w hw=>kr (ball_subset_closedBall hw))
     (fun _=>1) (fun _=>zero_le_one) φU into
     (fun t a₁ b₁=>by simpa only [Matrix.zero_apply,sub_zero] using written t a₁ b₁) unit
     (fun a₁ b₁ k=>by simpa only [Matrix.zero_apply,sub_zero,mul_one] using absolute a₁ b₁ k)
  refine ⟨⟨ball z (r/2),isOpen_ball⟩,mem_ball_self (half_pos rp),δ,δp,?_⟩
  intro k a₁ b₁
  obtain ⟨C,Cp,common⟩:=native a₁ b₁ k
  refine ⟨C,Cp,?_⟩
  intro ε he w wh
  simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,sub_zero,mul_one] using common (⟨ε,he⟩:Id) w (ball_subset_closedBall wh)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_counted_original_extreme_cap_keeps_all_its_genuine_charged_Gaussian_and_horizon_screen_readers_on_the_same_all_jet_measurement_head
