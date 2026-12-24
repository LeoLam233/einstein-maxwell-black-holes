import C30RTod6TheActualHorizontalGaussMetricOnItsSameUncutTiltedEndGraphRecoversItsTrueNativeErnstScaledGram
import C30RTod6TheActualFinalGaussLapseOnItsOwnChargedFixedAlphaSectionPaysAllItsSpatialJetsFromTheTrueUncutClockAndErnstFactor
import C30RTod6TheSameMovingEndGraphGivesAllInteriorSpatialRatesForItsTrueHorizontalGramAgainstItsZeroTimeChargedModel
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

local notation "Mat" => Matrix Ix4 Ix4 ℝ
private theorem matrixSlotPriceOJ (k:ℕ)(G:E→Mat)(x:E)(sm:ContDiffAt ℝ ∞ G x)(B:ℝ)(bp:0≤B)
    (bounds:∀i j:Ix4,‖iteratedFDeriv ℝ k (fun z=>G z i j) x‖≤B):
    ‖iteratedFDeriv ℝ k G x‖≤B:=by
  let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  apply (iteratedFDeriv ℝ k G x).opNorm_le_bound bp
  intro v
  apply (Matrix.norm_le_iff (mul_nonneg bp (Finset.prod_nonneg (fun i _=>norm_nonneg (v i))))).2
  intro i j
  have rd:=((col j).comp (row i)).iteratedFDeriv_comp_left sm (by simp : (k:ℕ∞ω)≤∞)
  have same:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _:Fin k=>E) ℝ=>T v) rd
  change iteratedFDeriv ℝ k (fun z=>G z i j) x v=iteratedFDeriv ℝ k G x v i j at same
  rw [←same]
  exact (iteratedFDeriv ℝ k (fun z=>G z i j) x).le_of_opNorm_le (bounds i j) v
noncomputable def c30rTod6NativeTiltedHorizontalGramRead (i k:Ix3) (b:((Mat×V₃)×(E×ℝ))):ℝ:=
   let G:=b.1.1
   let p:=b.1.2
   b.2.2*(G i.succ k.succ+p i*G 0 k.succ+p k*G i.succ 0+p i*p k*G 0 0)

private theorem exactGramPolynomialOJ (i k:Ix3):ContDiff ℝ ∞ (c30rTod6NativeTiltedHorizontalGramRead i k):=by
 let row(a:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj a
 let col(a:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj a
 let vi(a:Ix3):V₃→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) a
 let Z:=((Mat×V₃)×(E×ℝ))
 have slot(a b:Ix4):ContDiff ℝ ∞ (fun z:Z=>z.1.1 a b):=((col b).comp (row a)).contDiff.comp (contDiff_fst.comp contDiff_fst)
 have idx(a:Ix3):ContDiff ℝ ∞ (fun z:Z=>z.1.2 a):=(vi a).contDiff.comp (contDiff_snd.comp contDiff_fst)
 exact (contDiff_snd.comp contDiff_snd).mul ((((slot i.succ k.succ).add ((idx i).mul (slot 0 k.succ))).add ((idx k).mul (slot i.succ 0))).add (((idx i).mul (idx k)).mul (slot 0 0)))

/-- Actual horizontal tensor slots and the canonical positive lapse are measured
on a single open graph; the comparison uses a genuine ambient horizon matrix
and its original unscaled Ernst multiplier. -/
theorem c30rTod6_the_same_original_horizontal_graph_and_its_own_native_limit_Gram_receive_all_true_spatial_tensor_and_Killing_lapse_rates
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
      ∀(g:E→Mat)(a₀:E→ℝ)(O₀:Opens E),actualAxisRepack.symm (0,p)∈O₀→
      ContDiffOn ℝ ∞ g O₀→ContDiffOn ℝ ∞ a₀ O₀→
      (∃η>0,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈O₀,
        ‖restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0) y-g y‖≤C*ε ∧
        |(c30rGlobalL Qe 0 (X ε y))^(2/3:ℝ)-a₀ y|≤C*ε)→
      let σ:=fun p:Q=>N.product (u p,p)
      let κ:=fun p:Q=>(σ p).val
      let hRaw:=fun ε=>restMassActualNativeSpatialSectionPull (κ∘q ε) (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ)
      let Z:=actualGraphTiltedRepackImmersion (fun _:V₃=>(0:ℝ))
      ∃d>0,closedBall p d⊆closedBall p r ∧
        (∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃η>0,∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p d,
          ‖iteratedFDeriv ℝ n (c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe u ∘ q ε) x‖≤C*ε^γ) ∧
        ∀i k:Ix3,∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃η>0,∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p d,
         ‖iteratedFDeriv ℝ n (fun y=>hRaw ε y i k-a₀ (Z y)*g (Z y) i.succ k.succ) x‖≤C*ε^γ:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro B geom us law b ba h hs back j k p Ψ X w jf q r rp jets g a₀ O₀ z0 g₀s a₀s refPrice σ κ hRaw Z
  obtain ⟨r₁,r₁p,r₁r,η₁,η₁p,events,lap⟩:=
    c30rTod6_the_canonical_physical_Gauss_lapse_on_the_same_final_extreme_section_has_all_its_original_subcritical_jets
      adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap unit qa qb qψ a target u B geom us law b ba h hs back j r rp jets
  let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0)
  let A:=fun ε (z:E)=>(c30rGlobalL Qe 0 (X ε z))^(2/3:ℝ)
  obtain ⟨O,pO,ηa,ηap,_iv,_ivp,_ν,_νp,_cl,_clp,amb⟩:=
    c30rTod6_one_charged_physical_head_supplies_the_same_actual_stationary_column_and_all_ambient_jet_bounds_for_each_of_its_two_graphs
      adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap B geom 0 ⟨le_rfl,zero_le_one⟩ j
  let W:=O⊓O₀
  have jets₁ : ∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r₁,‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ:=by
     intro γ hγ n;obtain ⟨c,cp,δ,δp,pay⟩:=jets γ hγ n
     exact ⟨c,cp,δ,δp,fun ε he x hx=>pay ε he x (r₁r hx)⟩
  obtain ⟨d,dp,dr,K,Kc,Kv,KW,zk,θ,θp,fit⟩:=
    c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle j b h hs (B.inverseAngle j) W r₁ r₁p ⟨pO,z0⟩ jets₁
  have KO:K⊆(O:Set E):=fun _ h=>(KW h).1
  have get(n:ℕ):=(amb (ηa/2) ⟨half_pos ηap,half_lt_self ηap⟩).2.2.2.2.2.2 K Kc KO n (2/3:ℝ)
  obtain ⟨ηf,ηfp,rf,rfp,rfRead⟩:=refPrice
  let η:=min (min ηa ηf) (min η₁ θ)
  have ηp:0<η:=lt_min (lt_min ηap ηfp) (lt_min η₁p θp)
  have pre{ε:ℝ}(h:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) ηa ∧ ε∈Ioo (0:ℝ) ηf ∧ ε∈Ioo (0:ℝ) η₁ ∧ ε∈Ioo (0:ℝ) θ:=
     ⟨⟨h.1,h.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,⟨h.1,h.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩,
      ⟨h.1,h.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,⟨h.1,h.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  have gs(ε:ℝ)(he:ε∈Ioo (0:ℝ) η):ContDiffOn ℝ ∞ (G ε) O:=
    contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr ((amb ε (pre he).1).2.2.1 i))
  have gP(n:ℕ):∃C≥0,∀ε∈Ioo (0:ℝ) η,∀x∈K,‖iteratedFDeriv ℝ n (G ε) x‖≤C:=by
     obtain ⟨C,Cp,bound⟩:=get n
     exact ⟨C,Cp,fun ε he x hx=>matrixSlotPriceOJ n (G ε) x ((gs ε he).contDiffAt (O.isOpen.mem_nhds (KO hx))) C Cp ((bound ε (pre he).1 x hx).1)⟩
  have Rsub:closedBall p (d/2)⊆closedBall p r₁:=(closedBall_subset_closedBall (half_le_self dp.le)).trans dr
  refine ⟨d/2,half_pos dp,Rsub.trans r₁r,?_,?_⟩
  · intro γ hγ n
    obtain ⟨C,Cp,δ,δp,h⟩:=lap γ hγ n
    exact ⟨C,Cp,δ,δp,fun ε he x hx=>h ε he x (Rsub hx)⟩
  intro i₁ k₁ γ hγ n
  let f:=c30rTod6NativeTiltedHorizontalGramRead i₁ k₁
  have jetPay:=c30rTod6_the_smooth_spatial_Gram_on_a_genuine_moving_end_roof_inherits_the_actual_zero_plane_horizon_model_with_every_subcritical_jet
     p d η dp ηp W K W.isOpen Kc Kv KW w G A g a₀ f (exactGramPolynomialOJ _ _)
     (fun ε he=>(fit ε (pre he).2.2.2).1)
     (fun ε he=>(gs ε he).mono (fun y h=>h.1))
     (fun ε he=>((amb ε (pre he).1).2.2.2.2.1 (2/3:ℝ)).mono (fun y h=>h.1))
     (g₀s.mono (fun y h=>h.2)) (a₀s.mono (fun y h=>h.2)) gP
     (fun m=>by obtain ⟨C,Cp,bu⟩:=get m;exact ⟨C,Cp,fun ε he z hz=>(bu ε (pre he).1 z hz).2.2⟩)
     ⟨rf,rfp,fun ε he x hx=>rfRead ε (pre he).2.1 x (KW hx).2⟩
     (fun ξ hx m=>by obtain ⟨C,Cp,δ,δp,pay⟩:=jets₁ ξ hx m;exact ⟨C,Cp,δ,δp,fun ε he y hy=>pay ε he y (dr (ball_subset_closedBall hy))⟩)
     (fun ε he=>((fit ε (pre he).2.2.2).2).mono_left ball_subset_closedBall)
     (zk.mono_left ball_subset_closedBall) γ hγ n
  obtain ⟨C,Cp,δ,δp,rr⟩:=jetPay
  refine ⟨C,Cp,min δ η,lt_min δp ηp,?_⟩
  intro ε he x hx
  have e₁:ε∈Ioo (0:ℝ) δ:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have e₂:ε∈Ioo (0:ℝ) η:=⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have same(y:V₃)(hy:y∈ball p d):hRaw ε y i₁ k₁=
      f ((G ε (jf ε y),(actualGraphFullJetDisplay (w ε) y).2.2),(0,A ε (jf ε y))):=by
     have ev:=events ε (pre e₂).2.2.1 y (dr (ball_subset_closedBall hy))
     exact c30rTod6_the_original_horizontal_Gram_on_the_same_final_tilted_section_is_its_native_zero_sharp_spatial_shear_times_the_true_Ernst_power
       N Qe unit qa qb qψ u gap (X ε) (q ε) (w ε) (ball p d) isOpen_ball y hy us law
        (fit ε (pre e₂).2.2.2).1 ev.2.2.1 (fun z hz=>(events ε (pre e₂).2.2.1 z (dr (ball_subset_closedBall hz))).1) i₁ k₁
  have comp(y:V₃):f ((g (Z y),0),(0,a₀ (Z y)))=a₀ (Z y)*g (Z y) i₁.succ k₁.succ:=by simp [f,c30rTod6NativeTiltedHorizontalGramRead]
  have eq:(fun y=>hRaw ε y i₁ k₁-a₀ (Z y)*g (Z y) i₁.succ k₁.succ)=ᶠ[𝓝 x]
    (fun y=>f ((G ε (jf ε y),(actualGraphFullJetDisplay (w ε) y).2.2),(0,A ε (jf ε y)))-f ((g (Z y),0),(0,a₀ (Z y)))):=by
     filter_upwards [isOpen_ball.eventually_mem (closedBall_subset_ball (half_lt_self dp) hx)] with y hy
     rw [same y hy,comp]
  rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact rr ε e₁ x hx
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_horizontal_graph_and_its_own_native_limit_Gram_receive_all_true_spatial_tensor_and_Killing_lapse_rates
