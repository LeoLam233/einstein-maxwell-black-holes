import C30RTod5TheAlreadyCountedZeroGravityEndSuppliesOneActualFixedAlphaMeasurementBaseBeforeAnyLateNativeRoot
import C30RTod5TheSameCountedExtremeAngularBodyPaysBothActualNonlinearFirstJetsAndPhysicalPowerSignsInOneFiniteReceivingCoverR2
import C30RTod5TheSamePhysicalExtremeZeroClockAndItsTwoRealAngularMotionsGiveBothSharpCapDensityCancellationsAtEveryParameterR2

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

/-- Barrier data drawn from the very Gaussian which supplies the comparison
head: the same A, trace, two real angular motions, and positive/negative
physical power laws. No filled coordinate or maximal root has been selected. -/
structure C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(i:edgeComponents R.sectionSet)
    [ChartedSpace Ω ↥i.val][IsManifold I₂ ∞ ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(e:OpenPartialHomeomorph Q (ℝ×↥i.val))(l:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(tr:↥i.val→ℝ×ℝ×ℝ) where
  A : (j:↥i.val)→OriginalNativeChargedHorizonRoom H B.J j
  Γsmooth : ContMDiff I₂ RModel ∞ B.Γ
  angularInvariant : ∀t x,tr (D.P.eval t x)=tr x
  iso : ∀t x u v,actualOriginalChargedTangentGram A (D.P.eval t x)
    (mfderiv I₂ I₂ (D.P.eval t) x u) (mfderiv I₂ I₂ (D.P.eval t) x v)=actualOriginalChargedTangentGram A x u v
  driftRead : ∀k:↥i.val,∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A k).d→
    mfderiv I₂ I₂ (chartAt Ω k) x (mfderiv RModel I₂ (fun t:ℝ=>B.Φ (x,t)) 0 (1:ℝ))=
    chargedNativePhysicalDriftVector (A k).A (B.Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x)
  oldΓ : X.Γ=B.Γ
  oldγ : X.γ=actualOriginalChargedTangentGramCLM A
  oldY : ∀y,X.Y y=(orientedStationaryTime B.up 1) • mfderiv RModel I₂ (fun t=>D.P.eval t y) 0 (1:ℝ)
  oldW : ∀y,X.W y=(orientedStationaryTime B.up 1) • (mfderiv RModel I₂ (fun t:ℝ=>B.Φ (y,t)) 0 (1:ℝ))
  closed : ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥i.val=>chartAt Ω k) (fun _=>univ)
    (fun k=>Metric.ball (chartAt Ω k k) (A k).d) (fun _ _ _ _=>True)
    (fun k U d B₀=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A B.Γ B.Φ D.P.eval B.up tr k (Icc (1/2:ℝ) 1×ˢU) d B₀ ∧
     ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
     let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent B.J k B.Γ B.Φ ε) (c30rGlobalSharpTensor Qe s)
     let ref:=originalSharpExtremePhysicalLimit A B.Γ tr D.P.eval B.up k s
     DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
       ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
         ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B₀*ε→(G z).det<0 ∧
         ActualMaterialPowerSignsAt G ε 1 (1/2) m true z)
  retained : ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥i.val=>chartAt Ω k) (fun _=>univ)
    (fun k=>Metric.ball (chartAt Ω k k) (A k).d)
    (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt
      (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent B.J k B.Γ B.Φ ε) (c30rGlobalSharpTensor Qe s))
      (Icc (1/2:ℝ) 1×ˢU) (1/2) 1 d m)
    (fun k U d B₀=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice
      τ Qe R i k B.J B.Γ B.Φ D.P B.up A tr (Icc (1/2:ℝ) 1×ˢU) d B₀)
  pure : ∀s∈Icc (0:ℝ) 1,
    let k:=fun y=>actualAngularCapCanonicalFactor s (X.γ y (X.Y y) (X.Y y)) (tr y).1 (tr y).2.1 (tr y).2.2
    ∃Z:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
      (∀y,Z.Γ y=k y*X.Γ y ∧ Z.γ y=k y • c30rTod5NativeSharpEndScreen (X.γ y) (X.Y y) (actualAngularCapJitter s) ∧
        Z.Y y=X.Y y ∧ Z.W y=X.W y) ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z

set_option maxHeartbeats 0 in
/-- The originally registered zero-gravity choice pays the exact fixed-alpha
observer room of its own normalized Gaussian. The original zero section and
its three Ernst traces are kept, and the recut velocity is timelike throughout
the real positive small-radius room on the whole closed parameter interval. -/
theorem c30rTod5_the_same_original_zero_gravity_head_and_its_own_native_gaussian_pay_the_retained_switch_and_pure_power_data_before_the_late_cut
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
      Nonempty (C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry N Qe R i D U.chart l B X trace) :=by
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
  have limitsN(y:↥i.val):Tendsto (fun v:ℝ=>let p:=J₀ v y;(N.electric p,N.magnetic p,N.twist p)) atTop (𝓝 (trace y)):=by
    simpa only [nA,nB,nΨ] using limits y
  have htEq:horizon=trace:=funext (fun y=>tendsto_nhds_unique (horizonLimit y) (limitsN y))
  have lQ(y:↥i.val):Tendsto (fun v:ℝ=>let p:=J₀ v y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (trace y)):=by
    simpa only [aQ,bQ,ψQ] using limits y
  have retained:=((powers (1/2) (by norm_num) 1 one_pos).2)
  rw [htEq] at retained
  have shut:=
    c30rTod5_the_same_counted_charged_extreme_end_pays_every_true_closed_shoulder_first_jet_and_both_barrier_signs_before_choosing_any_actual_filling
      adm Qe aQ bQ ψQ R i up ⟨T,tp,per⟩ T tp D U.charted u V n model cycles A Arooms Γ gs gp pde rad W Φ wr φS φ₀
        wI φa iΦ gram perΦ iP comm actual J₀ trace (Eventually.of_forall write) limits
  have pure:=
    c30rTod5_the_actual_charged_extreme_cap_and_its_same_canonical_zero_trace_pay_both_densitized_drifts_at_every_true_sharp_parameter
      adm Qe aQ bQ ψQ R i D up T tp ⟨T,tp,per⟩ U.charted u V n model cycles J₀ trace lQ A Γ W Φ complete X xΓ xγ xY xW
  obtain ⟨_,ti,_,_⟩:=
    the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
      adm Qe aQ bQ ψQ R i up ⟨T,tp,per⟩ T tp D U.charted u V n model cycles A Arooms Γ gs gp pde rad W Φ wr φS φ₀
        wI φa iΦ gram perΦ iP comm actual J₀ trace write limits
  have derivative(y:↥i.val):mfderiv RModel I₂ (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=W y:=by
    have h:=DFunLike.congr_fun (wI y 0).mfderiv (1:ℝ)
    change mfderiv RModel I₂ (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at h
    rw [one_smul,φ₀ y] at h
    exact h
  have Pγ(s:ℝ)(y:↥i.val)(v w:TangentSpace I₂ y):
     actualOriginalChargedTangentGram A (D.P.eval s y) (mfderiv I₂ I₂ (D.P.eval s) y v) (mfderiv I₂ I₂ (D.P.eval s) y w)=actualOriginalChargedTangentGram A y v w:=by
    have Dcov:=
      c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift A (D.P.eval s) (rS.comp (contMDiff_const.prodMk contMDiff_id)) (by
        intro x
        let ee:=chartAt Ω x
        let yy:=D.P.eval s x
        let q:=chartAt Ω yy
        let σ₀:Ω→Ω:=q∘D.P.eval s∘ee.symm
        have xe:x∈ee.source:=mem_chart_source _ _
        have yq:yy∈q.source:=mem_chart_source _ _
        have eqp:D.P.eval s (ee.symm (ee x))=yy:=congrArg (D.P.eval s) (ee.left_inv xe)
        have eq:σ₀ (ee x)=q yy:=congrArg q eqp
        have hb:σ₀ (ee x)∈Metric.ball (q yy) (A yy).d:=eq.symm ▸ Metric.mem_ball_self (A yy).positive.2
        have src:=the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields R i D up T U.charted u V n model ⟨T,tp,per⟩ A (fun i=>(Arooms i).2) s x yy (ee x) (Metric.mem_ball_self (A x).positive.2) (eqp.symm ▸ yq) hb
        have h₁:=src.2.1
        have g₁:=src.2.2.1
        change (∀v:Ω,chargedTrueScreenH (A x).A (chargedGaussianAngleInjection (ee x)) v=chargedTrueScreenH (A yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v)) at h₁
        change (∀v w:Ω,chargedTrueScreenG (A x).A (chargedGaussianAngleInjection (ee x)) v w=chargedTrueScreenG (A yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v) (fderiv ℝ σ₀ (ee x) w)) at g₁
        rw [eq] at h₁ g₁
        exact ⟨h₁,g₁⟩)
    exact ((c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A (D.P.eval s y) _ _).symm.trans (Dcov.2 y v w)).trans (c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A y v w)
  refine ⟨B,theta,⟨{
    A:=A,Γsmooth:=gs,angularInvariant:=ti,iso:=Pγ,
    driftRead:=fun k y ys hy=>(congrArg (fun q:TangentSpace I₂ y=>mfderiv I₂ I₂ (chartAt Ω k) y q) (derivative y)).trans (wr k y ys hy),
    oldΓ:=xΓ,oldγ:=xγ,oldY:=xY,
    oldW:=fun y=>(xW y).trans (congrArg (fun v:TangentSpace I₂ y=>σ • v) (derivative y).symm),
    closed:=shut,retained:=retained,pure:=pure }⟩⟩


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_zero_gravity_head_and_its_own_native_gaussian_pay_the_retained_switch_and_pure_power_data_before_the_late_cut
