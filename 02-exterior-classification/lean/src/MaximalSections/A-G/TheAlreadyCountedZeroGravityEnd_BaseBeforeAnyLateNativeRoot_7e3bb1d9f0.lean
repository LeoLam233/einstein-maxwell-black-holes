import C30RTod5TheSameZeroGravityMemberKeepsItsOneOriginalGaussianModelAndItsEntirePhysicalExtremeCapPacket
import C30RTod5TheSameChargedExtremeAngularRoomKeepsBothItsRealMetricPricesAndThePhysicalCubeRootBeforeAnyClosedParameterOrRoot
import C30RTod5OneAlreadySelectedChargedExtremeRosterGivesTheTrueUnscaledTimelikeContactLineAtAllTimesAndCanonicalParametersR3
import C30RTod5TheTrueFixedAlphaSpatialComparisonBallReceivesAnActualOpenNeighborhoodOfItsOwnOriginalAngularFootR2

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

/-- One original extreme-end measurement chamber, chosen before any scale
for a comparison sphere or any native compact root. The canonical parameter
runs over the full closed interval even when the eventual true filling
has only its own strictly positive parameter band. -/
structure C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(l:ℝ) where
  up : Bool
  J : ℝ→ℝ×C→M
  Γ : C→ℝ
  Φ : C×ℝ→C
  W : ∀y:C,TangentSpace I₂ y
  T : C→ℝ→E→E
  η : ℝ
  d : ℝ
  R : ℝ
  ηp : 0<η
  dp : 0<d
  Rp : 0<R
  accepted : d*R≤η
  rS : ContMDiff I₃ I₂ ∞ (fun q:ℝ×C=>rot.eval q.1 q.2)
  φS : ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ
  φ₀ : ∀y,Φ (y,0)=y
  φa : ∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t)
  drift : ∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W
  boundΓ : ∀y,0<Γ y ∧ Γ y≤R
  invP : ∀t y,Γ (rot.eval t y)=Γ y
  invΦ : ∀t y,Γ (Φ (y,t))=Γ y
  commute : ∀s t y,rot.eval s (Φ (y,t))=Φ (rot.eval s y,t)
  inverseAngle : ∀i:C,ContMDiffOn I₂ I₂ ∞ (chartAt Ω i).symm (chartAt Ω i).target
  flight : let σ:=orientedStationaryTime up 1
    ∀r∈Ioo (0:ℝ) η,∀w:ℝ×C,∀t:ℝ,H.flow.eval t (J r w)=J r (w.1+σ*t,rot.eval (σ*t) w.2)
  event : ∀z>l,∀y,(N.product (0,e.symm (z,y))).val=J (Γ y*Real.exp (-z)) (-Real.exp z,Φ (y,z))
  travel : ∀s∈Icc (0:ℝ) 1,∀r∈Ioo (0:ℝ) d,∀t:ℝ,∀y:C,∃i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X₁:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X₁ q) v v<0
  raw : let X:=fun i ε=>originalChargedScaledCorotatingEvent J i Γ Φ ε∘
           c30rTod5OriginalFixedAlphaCoordinateChange (chartAt Ω i) Φ (-1)
        let G:=fun i ε s=>restMassActualNativeSpacetimeTensorPull (X i ε) (c30rGlobalSharpTensor Qe s)
        ∀i:C,let a:=chartAt Ω i
          let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
          ∃(O:Opens E)(d₁ L₀ L₁ ν l₁ m B₁ H₁:ℝ),
          0<d₁ ∧ 0≤L₀ ∧ 0≤L₁ ∧ 0<ν ∧ 0<l₁ ∧ 0<m ∧ 0≤B₁ ∧ 1≤H₁ ∧
          actualAxisRepack.symm (0,p)∈O ∧
          (O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4 ∧
          ∀ε∈Ioo (0:ℝ) d₁,
            (∀z∈O,c30rOriginalF H (X i ε z)≤1/2) ∧
            ∀s∈Icc (0:ℝ) 1,
            (∀k l:Ix4,ContDiffOn ℝ ∞ (fun z=>G i ε s z k l) O) ∧
            (∀k l:Ix4,∀n:ℕ,n≤2→∀z∈O,‖iteratedFDeriv ℝ n (fun w=>G i ε s w k l) z‖≤L₀) ∧
            ∀z∈O,(G i ε s z).det≤ -ν ∧ (G i ε s z).transpose=G i ε s z ∧
              (∃L:E≃L[ℝ]E,∀u v,chartB (G i ε s) z u v=graphMinkowskiPair (L u) (L v)) ∧
              G i ε s z 0 0≤ -m ∧ l₁≤graphActualClockSquare (G i ε s) (axisRead 0) z ∧
              graphMatrixPrice (G i ε s z)⁻¹ L₁ ∧ ‖(G i ε s z)⁻¹‖≤L₁ ∧
              mfderiv NativeSpaceTimeModel STModel (X i ε) z (T i ε z)=H.T (X i ε z) ∧
              |T i ε z 0|≤ε ∧ ‖T i ε z‖≤B₁ ∧
              0<c30rGlobalL Qe s (X i ε z) ∧ (c30rGlobalL Qe s (X i ε z))^(1/3:ℝ)≤H₁

set_option maxHeartbeats 0 in
/-- The originally registered zero-gravity choice pays the exact fixed-alpha
observer room of its own normalized Gaussian. The original zero section and
its three Ernst traces are kept, and the recut velocity is timelike throughout
the real positive small-radius room on the whole closed parameter interval. -/
theorem c30rTod5_the_same_counted_zero_gravity_cap_pays_its_entire_fixed_alpha_measurement_base_before_every_actual_late_root
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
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
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted 0 X phase θ→
    (∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)→
    ∃ B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe U.chart D.P l,
      θ=chartAt Ω ∧
      (∃A:(x:↥i.val)→OriginalNativeChargedHorizonRoom H B.J x,
        OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders
          R i D B.J J₀ U.charted A B.Γ B.W B.Φ ∧ X.Γ=B.Γ ∧ X.γ=actualOriginalChargedTangentGramCLM A ∧
        (∀y,X.Y y=(orientedStationaryTime B.up 1) • mfderiv RModel I₂ (fun t=>D.P.eval t y) 0 (1:ℝ)) ∧
        (∀y,X.W y=(orientedStationaryTime B.up 1) • B.W y)) ∧
      OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N Qe R i D B.up U.charted B.J J₀ X:=by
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
  obtain ⟨_,A,Γ,W,Φ,complete,xΓ,xγ,xY,xW,_,_,_⟩:=plate
  have motion:=model
  obtain ⟨_,_,_,_,_,_,_,_,rS,_,_,_,_,_,_,_,_,_,η,ηp,originalFlight⟩:=motion
  have angular:=complete
  obtain ⟨_,gs,gp,_,_,iP,_,_,φS,φ₀,wI,φa,iΦ,_,_,_,comm,write⟩:=angular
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
  exact ⟨B,theta,⟨A,complete,xΓ,xγ,xY,xW⟩,packet⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_counted_zero_gravity_cap_pays_its_entire_fixed_alpha_measurement_base_before_every_actual_late_root
