import C30RTod6TheOriginalOldJacobiLapseOnItsOwnGenuineChargedFixedAlphaGraphDecaysAtEverySubcriticalExponentAndSpatialOrder
import C30RTod6TheSameFinalGaussNormalReadsItsExactSquaredNativePressureAndTrueErnstWeightInTheActualMovingEndGraph
import C30RTod6EachActualChargedRoofScalePaysItsOwnOriginalOrbitEventAndPositiveSmallSlopeReserve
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

set_option maxRecDepth 8192 in
/-- The actual final positive Killing lapse, on this same singular end, has every genuine spatial subcritical rate in the graph of its own section. -/
theorem c30rTod6_the_canonical_physical_Gauss_lapse_on_the_same_final_extreme_section_has_all_its_original_subcritical_jets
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
    (a:ℝ)(target:e.target=Ioi a×ˢ(univ:Set ↥i.val))(u:Q→ℝ):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ContMDiff CutModel RModel ∞ u→(∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H u p))→
    ∀(b:ℝ),max a l<b→∀(h:ℝ×↥i.val→ℝ),ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val))→
    (∀d>b,∀α,h (d,α)=orientedStationaryTime B.up 1*u (e.symm (d,D.P.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α)))))))→
    ∀j:↥i.val,let k:=chartAt Ω j
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let X:=fun ε=>originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ ε ∘ Ψ
      let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      let jf:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
      let q:=fun ε (x:V₃)=>e.symm (-Real.log (ε*x 0),D.P.eval (-(w ε x/ε)) (B.Φ (k.symm (x 1,x 2),-(x 0*w ε x))))
      ∀r>0,(∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
        ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ)→
      ∃d>0,closedBall p d⊆closedBall p r ∧ ∃η>0,
      (∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p d,X ε (jf ε x)=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source ∧
       ContMDiffAt NativeSpaceTimeModel STModel ∞ (X ε) (jf ε x) ∧ ContDiffAt ℝ ∞ (w ε) x) ∧
      ∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p d,
        ‖iteratedFDeriv ℝ n ((c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe u) ∘ q ε) x‖≤c*ε^γ:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro B geom us law b ba h hs back j k p Ψ X w jf q r rp jets
  let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0)
  let T:=c30rTod6MeasuredOriginalKillingColumnOnThisFixedAlphaWriter B j
  let a₀:=fun ε z=>(c30rGlobalL Qe 0 (X ε z))^(-(2/3):ℝ)
  obtain ⟨O,pO,ηa,ηap,inv,invp,ν,νp,clk,clkp,amb⟩:=
    c30rTod6_one_charged_physical_head_supplies_the_same_actual_stationary_column_and_all_ambient_jet_bounds_for_each_of_its_two_graphs
      adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap B geom 0 ⟨le_rfl,zero_le_one⟩ j
  obtain ⟨O₀,ηr,A₀,A₁,v₀,l₁,m₀,D₀,L₀,ηrp,A₀p,A₁p,v₀p,l₁p,m₀p,_,_,p₀,room,_⟩:=B.raw j
  let W:=O⊓O₀
  obtain ⟨d,dp,dr,K,Kc,Kv,KW,zK,θ,θp,fit⟩:=
    c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle j b h hs (B.inverseAngle j) W r rp ⟨pO,p₀⟩ jets
  have KO:K⊆(O:Set E):=fun z hz=>(KW hz).1
  obtain ⟨ηe,ηep,actual⟩:=c30rTod6_each_small_physical_scale_of_this_fixed_alpha_roof_hits_its_own_uncut_section_directly_from_the_actual_clock_and_relabel N Qe e D.P l a B target u b ba h back
  obtain ⟨a₁,a₁p,stable⟩:=c30rTod6_the_single_original_inverse_clock_floor_pays_a_uniform_positive_pressure_for_every_small_measured_slope inv clk clkp
  obtain ⟨C,Cp,ηD,ηDp,gradient⟩:=jets (1/2) (by constructor <;> norm_num) 1
  let J:=‖actualGraphWrittenDualCLM‖*C
  have cont:Continuous (fun t:ℝ=>J*t^(1/2:ℝ)):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have j0:J*(0:ℝ)^(1/2:ℝ)=0:=by rw [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),mul_zero]
  have tends:Tendsto (fun t:ℝ=>J*t^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by simpa only [j0] using cont.continuousAt (x:=0) |>.tendsto
  obtain ⟨v,vp,vfit⟩:=Metric.mem_nhds_iff.mp (show {t:ℝ|J*t^(1/2:ℝ)<a₁}∈𝓝 0 from tends (Iio_mem_nhds a₁p))
  let δ:=min (min ηa ηe) (min θ (min ηD v))
  have δp:0<δ:=lt_min (lt_min ηap ηep) (lt_min θp (lt_min ηDp vp))
  have pre {ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) ηa ∧ ε∈Ioo (0:ℝ) ηe ∧ ε∈Ioo (0:ℝ) θ ∧ ε∈Ioo (0:ℝ) ηD ∧ ε∈ball 0 v:=by
    have e₁:ε<min ηa ηe:=he.2.trans_le (min_le_left _ _)
    have e₂:ε<min θ (min ηD v):=he.2.trans_le (min_le_right _ _)
    have e₃:ε<min ηD v:=e₂.trans_le (min_le_right _ _)
    exact ⟨⟨he.1,e₁.trans_le (min_le_left _ _)⟩,⟨he.1,e₁.trans_le (min_le_right _ _)⟩,
       ⟨he.1,e₂.trans_le (min_le_left _ _)⟩,⟨he.1,e₃.trans_le (min_le_left _ _)⟩,
       by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1] using e₃.trans_le (min_le_right _ _)⟩
  have event(ε:ℝ)(he:ε∈Ioo (0:ℝ) δ)(x:V₃)(hx:x∈closedBall p d): X ε (jf ε x)=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source ∧
     ContMDiffAt NativeSpaceTimeModel STModel ∞ (X ε) (jf ε x):=by
    have zk: jf ε x∈K := (fit ε (pre he).2.2.1).2 hx
    have rw₀:=room (KW zk).2
    have xx:=actual j ε (pre he).2.1 x rw₀
    exact ⟨xx.1,xx.2,(amb ε (pre he).1).1.contMDiffAt (O.isOpen.mem_nhds (KO zk))⟩
  have jet(n:ℕ):=(amb (ηa/2) ⟨half_pos ηap,half_lt_self ηap⟩).2.2.2.2.2.2 K Kc KO n (-(2/3):ℝ)
  refine ⟨d/2,half_pos dp,(closedBall_subset_closedBall (half_le_self dp.le)).trans dr,δ,δp,?_,?_⟩
  · intro ε he x hx
    have xd:x∈ball p d:=closedBall_subset_ball (half_lt_self dp) hx
    have ev:=event ε he x (ball_subset_closedBall xd)
    exact ⟨ev.1,ev.2.1,ev.2.2,(fit ε (pre he).2.2.1).1.contDiffAt (isOpen_ball.mem_nhds xd)⟩
  apply c30rTod6_each_measured_positive_lapse_on_a_genuine_charged_end_roof_has_all_true_spatial_jet_rates_on_the_same_physical_ball
    p d δ dp δp O K O.isOpen KO w G T a₀ (fun ε=>(c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe u) ∘ q ε) inv ν (clk/2) invp.le νp (half_pos clkp)
  · exact fun ε he=>(fit ε (pre he).2.2.1).1
  · exact fun ε he=>(amb ε (pre he).1).2.2.1
  · exact fun ε he=>(amb ε (pre he).1).2.2.2.1
  · exact fun ε he=>(amb ε (pre he).1).2.2.2.2.1 _
  · intro n i j
    obtain ⟨C,C0,cb⟩:=jet n
    exact ⟨C,C0,fun ε he y hy=>(cb ε (pre he).1 y hy).1 i j⟩
  · intro n
    obtain ⟨C,C0,cb⟩:=jet n
    exact ⟨C,C0,fun ε he y hy=>(cb ε (pre he).1 y hy).2.1⟩
  · intro n
    obtain ⟨C,C0,cb⟩:=jet n
    exact ⟨C,C0,fun ε he y hy=>(cb ε (pre he).1 y hy).2.2⟩
  · intro γ hγ n
    obtain ⟨c,c0,t,tp,rate⟩:=jets γ hγ n
    exact ⟨c,c0,t,tp,fun ε he x hx=>rate ε he x (dr (ball_subset_closedBall hx))⟩
  · exact fun ε he=>((fit ε (pre he).2.2.1).2).mono_left ball_subset_closedBall
  · intro ε he x hx
    let z:=jf ε x
    let vs:= (actualGraphFullJetDisplay (w ε) x).2.2
    have zk:z∈K:=(fit ε (pre he).2.2.1).2 (ball_subset_closedBall hx)
    obtain ⟨neg,sy,iv,push,leg,lp,clock,tim⟩:=(amb ε (pre he).1).2.2.2.2.2.1 z (KO zk)
    have Dx:‖fderiv ℝ (w ε) x‖≤C*ε^(1/2:ℝ):=by simpa only [norm_iteratedFDeriv_one] using gradient ε (pre he).2.2.2.1 x (dr (ball_subset_closedBall hx))
    have sp:‖vs‖<a₁:=calc
      _ ≤ ‖actualGraphWrittenDualCLM‖*(C*ε^(1/2:ℝ)) := (actualGraphWrittenDualCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left Dx (norm_nonneg _))
      _ = J*ε^(1/2:ℝ) := (mul_assoc _ _ _).symm
      _ < a₁ := vfit (pre he).2.2.2.2
    have sq:=c30rTod6_the_actual_final_Gauss_lapse_on_its_own_true_moving_extreme_section_has_the_precise_weighted_sharp_conormal_square
      N Qe unit qa qb qψ u gap (X ε) (q ε) (w ε) (T ε z) (ball p d) isOpen_ball x hx us law (fit ε (pre he).2.2.1).1
       (event ε he x (ball_subset_closedBall hx)).2.2 (fun y hy=>(event ε he y (ball_subset_closedBall hy)).1)
       sy (isUnit_iff_ne_zero.mpr ((neg.trans_lt (neg_lt_zero.mpr νp)).ne)) push
    exact ⟨iv,neg,stable (G ε z) vs iv clock sp,leg,sq.1,by simpa only [G,T,a₀,Function.comp_apply,z,jf] using sq.2⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_canonical_physical_Gauss_lapse_on_the_same_final_extreme_section_has_all_its_original_subcritical_jets
