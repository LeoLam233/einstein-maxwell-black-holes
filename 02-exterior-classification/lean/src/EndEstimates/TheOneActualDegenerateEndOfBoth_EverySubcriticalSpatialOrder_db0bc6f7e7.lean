import C30RTod6TheOneWholeMixedRosterGivesTheActualPositiveCollarsAndBothOriginalGraphRoofsInTheVerySameMarkedChargedGaussiansR2
import C30RTod6TheUncutHorizontalGramAndItsActualPositiveLapseMakeTheirFullSpatialJetsAtTheSamePhysicalExtremeEndPoints
import C30RTod6TheTrueOriginalAngularZeroTimeScreenAndRadialGammaAreTheExplicitModelOfItsHorizontalEndMetric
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
/-- The original quotient point of a fixed-alpha graph at a true scale,
read with the very same stationary clock and angular action. -/
def c30rTod6MarkedFixedAlphaGraphPoint {C:Type*}[TopologicalSpace C]
   (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(Φ:C×ℝ→C)(k:OpenPartialHomeomorph C Ω)
   (h:ℝ×C→ℝ)(ε:ℝ)(x:V₃):Q:=
 let w:=ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
 e.symm (-Real.log (ε*x 0),rot.eval (-(w/ε)) (Φ (k.symm (x 1,x 2),-(x 0*w))))

/-- Uniform bounds for every prescribed spatial derivative and each fixed
subcritical exponent, with the chart chosen before either is supplied. -/
def C30RTod6OriginalCylinderSubcriticalRate (f:ℝ→V₃→ℝ)(p:V₃)(r:ℝ):Prop:=
 ∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
    ‖iteratedFDeriv ℝ n (f ε) x‖≤C*ε^γ

/-- The whole cylinder of the two original sections. The radial and angular
metric coefficients are the explicit original charged horizon fields. -/
def C30RTod6BothPhysicalLapsesAndTheActualHorizontalGaussMetricHaveTheirChargedCylindricalRates
   (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(N:RestActualOriginalPhysicalEndReceipt H τ)
   (Qe:ActualNormalizedErnstPotentials H)(R:OriginalC30RSignedDegreeSection H)
   (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)
   (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)
   (ch:ChartedSpace Ω ↥i.val)(a l:ℝ)(tr:↥i.val→ℝ×ℝ×ℝ)(u w Nold:C30RBase H→ℝ):Prop:=
 letI:ChartedSpace Ω ↥i.val:=ch
 letI:ChartedSpace V₃ (C30RBase H):=H.actualOrbitChartedSpace
 ∃B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
 ∃(J:ℝ→ℝ×↥i.val→M)(A:(y:↥i.val)→OriginalNativeChargedHorizonRoom H J y),
 B.J=J ∧ OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R i D J J₀ ch A B.Γ B.W B.Φ ∧
 ∃(bo bf:ℝ)(ho hf:ℝ×↥i.val→ℝ),max a l<bo ∧ max a l<bf ∧
 ContMDiffOn I₃ RModel ∞ ho (Ioi bo×ˢ(univ:Set ↥i.val)) ∧ ContMDiffOn I₃ RModel ∞ hf (Ioi bf×ˢ(univ:Set ↥i.val)) ∧
 (∀d>bo,∀α,ho (d,α)=orientedStationaryTime B.up 1*u (e.symm (d,D.P.eval (-(ho (d,α))) (B.Φ (α,-(Real.exp (-d)*ho (d,α))))))) ∧
 (∀d>bf,∀α,hf (d,α)=orientedStationaryTime B.up 1*w (e.symm (d,D.P.eval (-(hf (d,α))) (B.Φ (α,-(Real.exp (-d)*hf (d,α))))))) ∧
 ∀j:↥i.val,let k:=chartAt Ω j
   let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
   let qo:=c30rTod6MarkedFixedAlphaGraphPoint e D.P B.Φ k ho
   let qf:=c30rTod6MarkedFixedAlphaGraphPoint e D.P B.Φ k hf
   let σ:=fun p=>(N.product (w p,p))
   let z:=fun p=>(σ p).val
   let hraw:=fun ε=>restMassActualNativeSpatialSectionPull (z∘qf ε) (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ)
   ∃r>0,
    C30RTod6OriginalCylinderSubcriticalRate (fun ε=>Nold∘qo ε) p r ∧
    C30RTod6OriginalCylinderSubcriticalRate (fun ε=>c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w∘qf ε) p r ∧
    ∀a₁ b₁:Ix3,C30RTod6OriginalCylinderSubcriticalRate (fun ε x=>hraw ε x a₁ b₁-
      C30RSeatEnds.c30rTod6SameOriginalGammaAndRankOneScreenCylinder A B.Γ tr D.P.eval B.up j x a₁ b₁) p r

set_option maxRecDepth 8192 in
theorem c30rTod6_the_two_measured_physical_lapses_and_the_original_horizontal_Gauss_metric_converge_on_their_one_charged_cylindrical_end_with_every_subcritical_spatial_jet
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)(unit:N.a=1)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    {u w:Q→ℝ}{harm:OpenPartialHomeomorph Q V₃}
    (Kold:RestMassActualOneGraphNativeADMBook H τ N u harm)(tag:Kold.hasNativeWindows)(kp:∀q,0<Kold.N q)
    (a:ℝ)(tar:e.target=Ioi a×ˢ(univ:Set ↥i.val))
    (oldSmooth:letI:=H.actualOrbitChartedSpace;ContMDiff CutModel RModel ∞ u ∧ ContMDiff CutModel STModel ∞ (restMassActualOriginalGraphSection H τ N u))
    (finalSmooth:letI:=H.actualOrbitChartedSpace;ContMDiff CutModel RModel ∞ w ∧ ∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p))
    (receipt:C30RTod6BothActualOriginalClockRoofsAreMeasuredOnOneCountedChargedGaussian H N Qe R P i D e J₀ ch a l u w):
    C30RTod6BothPhysicalLapsesAndTheActualHorizontalGaussMetricHaveTheirChargedCylindricalRates H N Qe R i D e J₀ ch a l tr u w Kold.N:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI:T2Space ↥i.val:=inferInstanceAs (T2Space ↥i.val)
  obtain ⟨B,geom,oldRoof,lastRoof⟩:=receipt
  obtain ⟨bo,bol,ho,hos,oldForward,oldBack,oldRate⟩:=oldRoof
  obtain ⟨bf,bfl,hf,hfs,lastForward,lastBack,lastRate⟩:=lastRoof
  have geomCopy:=geom
  obtain ⟨T₀,fun₀,V₀,n₀,Tp,per,model,A,Jread,complete⟩:=geomCopy
  let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if B.up then H else H.horizonTimeReverse).actualExpBase (V₀ y,r • n₀ y)
  have angular:=complete
  obtain ⟨Arooms,gs,gp,pde,_,iP,rad,wr,φS,φ₀,wI,φa,iΦ,gram,perΦ,actual,comm,write⟩:=angular
  have limits:=C30RSeatEnds.c30rTod6_the_true_zero_time_horizon_matrix_and_its_actual_Ernst_multiplier_are_jointly_read_in_the_same_original_extreme_writer
    adm Qe aQ bQ ψQ R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ tr (Eventually.of_forall write) trace 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨B,J,A,Jread,complete,bo,bf,ho,hf,bol,bfl,hos,hfs,oldBack,lastBack,?_⟩
  intro j k p qo qf σ z hraw
  obtain ⟨ro,rop,m,mp,δ,δp,oldEv,oldJet⟩:=oldRate j
  obtain ⟨do_,dop,po⟩:=c30rTod6_the_actual_positive_Jacobi_lapse_of_the_original_old_section_decays_at_every_spatial_order_in_its_same_charged_fixed_alpha_end
     adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap unit Kold tag kp B geom oldSmooth.1 oldSmooth.2 bo ho hos j ro rop m mp δ δp oldEv oldJet
  obtain ⟨rf,rfp,finalJet⟩:=lastRate j
  let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
  let Z:=actualGraphTiltedRepackImmersion (fun _:V₃=>(0:ℝ))
  let X₀:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
  let jac:E→Matrix Ix4 Ix4 ℝ:=fun y i k=>fderiv ℝ Ψ y (eAxis k) i
  let g:=fun y=>(jac y).transpose*(show Matrix Ix4 Ix4 ℝ from originalSharpExtremePhysicalLimit A B.Γ tr D.P.eval B.up j 0 (Ψ y))*(jac y)
  let ref:=fun (a₁:Fin 3)(v:E)=>originalSharpADMPotentialSlot a₁ (tr (k.symm (chargedGaussianAngleProjection v)))
  let G₀:=actualCorotatingLimitingMetric A B.Γ B.W B.Φ j
  let T:=originalSharpCorotatingWrittenVelocity D.P.eval B.up j
  let a₀:=fun y=>((fun b:Fin 8→ℝ=>actualSharpEightD b/actualSharpEightQ b) (originalSharpSpacetimeBookEight 0 0 (actualSharpEndBookOfTrace 0 G₀ (T 0) ref (Ψ y))))^(2/3:ℝ)
  obtain ⟨O,pO,sG,sA,e₀,e₀p,C₀,C₀p,bound⟩:=limits j
  have boundB:∃η>0,∃s≥0,∀ε∈Ioo (0:ℝ) η,∀y∈O,
        ‖restMassActualNativeSpacetimeTensorPull (X₀ ε∘Ψ) (c30rGlobalSharpTensor Qe 0) y-g y‖≤s*ε ∧
        |(c30rGlobalL Qe 0 (X₀ ε (Ψ y)))^(2/3:ℝ)-a₀ y|≤s*ε:=by
    refine ⟨e₀,e₀p,C₀,C₀p,?_⟩
    simpa only [X₀,Jread,Function.comp_apply] using bound
  obtain ⟨df,dfp,_,pf,pg⟩:= c30rTod6_the_same_original_horizontal_graph_and_its_own_native_limit_Gram_receive_all_true_spatial_tensor_and_Killing_lapse_rates
    adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap unit qa qb qψ a tar w B geom finalSmooth.1 finalSmooth.2 bf bfl hf hfs lastBack j rf rfp finalJet g a₀ O pO sG sA boundB
  let rr:V₃→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 0
  let va:V₃→Ω:=fun x=>(x 1,x 2)
  have ac:Continuous va:=(show V₃→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) 1).continuous.prodMk (show V₃→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) 2).continuous
  let sub:=rr ⁻¹' Ioi (0:ℝ) ∩ va ⁻¹' (k.target∩ball (k j) (A j).d)
  have op:IsOpen sub:=(isOpen_Ioi.preimage rr.continuous).inter ((k.open_target.inter isOpen_ball).preimage ac)
  have foot:=c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns (k j)
  have pc:p∈sub:=by
    change 0<p 0 ∧ ((p 1,p 2)∈k.target ∧ (p 1,p 2)∈ball (k j) (A j).d)
    rw [show p 0=1 from foot.1,show (p 1,p 2)=k j from foot.2]
    exact ⟨zero_lt_one,k.map_source (mem_chart_source Ω j),mem_ball_self (A j).positive.2⟩
  obtain ⟨r₀,r₀p,live⟩:=Metric.isOpen_iff.mp op p pc
  let r:=min (min do_ df) (r₀/2)
  have rpos:0<r:=lt_min (lt_min dop dfp) (half_pos r₀p)
  have Osub:closedBall p r⊆closedBall p do_:=closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  have Fsub:closedBall p r⊆closedBall p df:=closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))
  have ins:closedBall p r⊆ball p r₀:=closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self r₀p))
  refine ⟨r,rpos,?_,?_,?_⟩
  · intro γ hγ n;obtain ⟨c,cp,t,tp,h⟩:=po γ hγ n
    exact ⟨c,cp,t,tp,fun ε he y hy=>h ε he y (Osub hy)⟩
  · intro γ hγ n;obtain ⟨c,cp,t,tp,h⟩:=pf γ hγ n
    exact ⟨c,cp,t,tp,fun ε he y hy=>h ε he y (Fsub hy)⟩
  · intro i₁ j₁ γ hγ n
    obtain ⟨c,cp,t,tp,bound⟩:=pg i₁ j₁ γ hγ n
    refine ⟨c,cp,t,tp,?_⟩
    intro ε he y hy
    have eq:(fun x=>hraw ε x i₁ j₁-c30rTod6SameOriginalGammaAndRankOneScreenCylinder A B.Γ tr D.P.eval B.up j x i₁ j₁)=ᶠ[𝓝 y]
         (fun x=>hraw ε x i₁ j₁-a₀ (Z x)*g (Z x) i₁.succ j₁.succ):=by
       filter_upwards [op.eventually_mem (live (ins hy))] with x hx
       have ee:=C30RSeatEnds.c30rTod6_the_original_zero_time_charged_Gaussian_model_of_the_actual_horizontal_Gram_is_its_Gamma_radial_form_and_the_same_rank_one_angular_screen
          A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram actual tr D.P.eval B.up j x hx.2.1 hx.1 hx.2.2 i₁ j₁
       exact congrArg (fun t:ℝ=>hraw ε x i₁ j₁-t) ee.symm
    rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds]
    exact bound ε he y (Fsub hy)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_two_measured_physical_lapses_and_the_original_horizontal_Gauss_metric_converge_on_their_one_charged_cylindrical_end_with_every_subcritical_spatial_jet
