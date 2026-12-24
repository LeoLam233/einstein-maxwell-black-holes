import C30RTod6TheActualOriginalUnitJacobiSectionOnItsTrueOldMaximalRoomHasEveryStrictlySubcriticalFixedAlphaSpatialJet
import C30RTod6TheOriginalUnitJacobiAndUncutSharpSectionsHaveTheirOwnTrueFixedAlphaRegraphAtEachSelectedParameterFromTheActualNativePressure
import C30RTod6OneActualChargedGaussianAtEitherOriginalMetricPaysItsFullFixedAlphaHorizonRemainderAndAllNativeAmbientJetsBeforeEitherMaximalGraphIsInserted
import C30RTod5TheSameTrueFixedAlphaExtremeHeightIsSmoothInItsOriginalNativeWindowAndRegistersTheActualUncutGraphEventThroughoutThatWindowR4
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
/-- One already counted Gaussian and the old section in its original unit book
give its actual all-order spatial roof, its true event and its original
stationary column in the same physical chamber as the horizontal end. -/
theorem c30rTod6_the_actual_old_Jacobi_section_on_the_same_counted_charged_Gaussian_has_its_true_full_subcritical_fixed_alpha_jet_and_physical_clock
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l a:ℝ)
    (T:M→ℝ)(time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (target:e.target=Ioi a×ˢ(univ:Set ↥i.val))
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→ContMDiff CutModel RModel ∞ u→
    (∀q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀β:ℝ,0<β→β<1→∃b A:ℝ,0≤A ∧ ∀q∈e.source,b≤(e q).1→
      |u q|≤A+(1+32*β)*(Real.exp (-(e q).1))^(-β))→
    let σ:=orientedStationaryTime B.up 1
    let f:=fun z:ℝ×↥i.val=>σ*u (e.symm z)
    ∃b>max a l,∃h:ℝ×↥i.val→ℝ,
      ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val)) ∧
      EqOn (h∘(fun z:ℝ×↥i.val=>(z.1,B.Φ (D.P.eval (f z) z.2,Real.exp (-z.1)*f z)))) f (Ioi b×ˢ(univ:Set ↥i.val)) ∧
      (∀d>b,∀y,h (d,y)=σ*u (e.symm (d,D.P.eval (-h (d,y)) (B.Φ (y,-(Real.exp (-d)*h (d,y))))))) ∧
      ∀j:↥i.val,let k:=chartAt Ω j
        let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
        let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
        let X:=fun ε=>originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ ε ∘ Ψ
        let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
        let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
        let jf:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
        let q:=fun ε (x:V₃)=>e.symm (-Real.log (ε*x 0),D.P.eval (-(w ε x/ε)) (B.Φ (k.symm (x 1,x 2),-(x 0*w ε x))))
        ∃r>0,∃m>0,∃η>0,
        (∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p r,
          X ε (jf ε x)=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source ∧
          ContMDiffAt NativeSpaceTimeModel STModel ∞ (X ε) (jf ε x) ∧
          m≤actualGraphNativeFullJetPressure (G ε) (actualGraphFullJetDisplay (w ε) x)) ∧
        ∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
          ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro B geom es us old heights σ f
  obtain ⟨b,ba,h,hs,forward,back,values⟩:=c30rTod6_the_original_already_solved_unit_or_horizontal_graph_has_one_actual_extreme_fixed_alpha_regraph_with_its_own_true_subcritical_values_and_physical_events
    N Qe T time e D.P l a B target 1 ⟨zero_le_one,le_rfl⟩ u gap es us old heights
  refine ⟨b,ba,h,hs,forward,back,?_⟩
  obtain ⟨T₀,fun₀,V₀,n₀,Tp,per,model,A,Jread,complete⟩:=geom
  let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if B.up then H else H.horizonTimeReverse).actualExpBase (V₀ y,r • n₀ y)
  have angular:=complete
  obtain ⟨Arooms,gs,gp,pde,_,iP,rad,wr,φS,φ₀,wI,φa,iΦ,gram,perΦ,actual,comm,write⟩:=angular
  have pos(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (gap x hx)).1,(c30rGlobalSharpPrices Qe s ss x (gap x hx)).1⟩
  have native:=c30rTod5_one_original_charged_extreme_angular_room_has_a_true_buffered_fixed_alpha_spacetime_room_with_uniform_metric_and_comparison_cube_root_through_zero
      adm Qe aQ bQ ψQ R i B.up T₀ Tp ⟨T₀,Tp,per⟩ D ch fun₀ V₀ n₀ model cycles J₀ tr trace pos A B.Γ B.W B.Φ complete (Eventually.of_forall write)
  have all:=C30RSeatEnds.c30rTod6_each_actual_charged_Gaussian_pays_its_full_fixed_alpha_model_remainder_and_all_ambient_derivatives_for_the_same_chosen_original_parameter
    adm Qe aQ bQ ψQ R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ tr (Eventually.of_forall write) trace 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨s₀,Ha,Ha0,hval⟩:=heights (1/2) (by norm_num) (by norm_num)
  have half:∀q∈e.source,s₀≤(e q).1→|u q|≤Ha+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)):=by
    intro q he hd
    have pay:=hval q he hd
    norm_num at pay ⊢ <;> exact pay
  have ss:σ^2=1:=by cases hr:B.up <;> simp [σ,hr,orientedStationaryTime]
  intro j k p Ψ X G w jf q
  obtain ⟨O₀,η,A₀,A₁,ν,ℓ,t₀,D₀,L₀,ηp,A₀p,A₁p,νp,ℓp,tp,_,_,pO,room,p0,pq,price⟩:=native j
  obtain ⟨O₁,pO₁,δj,δjp,jets⟩:=all j
  let W:=O₀⊓O₁
  have pW:actualAxisRepack.symm (0,p)∈W:=⟨pO,pO₁⟩
  obtain ⟨δh,δhp,hroof⟩:=
    c30rTod5_the_real_fixed_alpha_height_and_the_same_original_extreme_material_writer_register_the_exact_smooth_old_maximal_roof
      N e B.J B.Γ B.Φ D.P a b s₀ Ha σ B.η B.R ss B.ηp B.Rp B.boundΓ B.invP B.invΦ B.commute B.flight
      (fun v hv=>B.event v ((le_max_right _ _).trans_lt (ba.trans hv))) u h target half back hs j (B.inverseAngle j) 1 one_pos
  let Uset: Set V₃:={x:V₃|x 0∈Ioo (1/4:ℝ) 4 ∧ (x 1,x 2)∈k.target}
  let U:Opens V₃:=⟨Uset,(hroof (δh/2) ⟨half_pos δhp,half_lt_self δhp⟩).1⟩
  have pU:p∈U:=by
    refine ⟨?_,?_⟩
    · change p 0=1 at p0
      rw [p0];constructor <;> norm_num
    · change (p 1,p 2)=k j at pq
      rw [pq];exact k.map_source (mem_chart_source Ω j)
  let δ:=min η (min δj δh)
  have dp:0<δ:=lt_min ηp (lt_min δjp δhp)
  have nearO{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) η:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have nearJ{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) δj:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have nearH{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) δh:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have idG:=c30rSharpIdentityAtOriginalParameter Qe
  have source(ε:ℝ)(he:ε∈Ioo (0:ℝ) δ):ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) W ∧ MapsTo (X ε) W H.outside:=by
    have base:=price ε (nearO he)
    have hsX:=base.1.mono (show (W:Set E)⊆O₀ from fun _ h=>h.1)
    have doc:=base.2.1.mono_left (show (W:Set E)⊆O₀ from fun _ h=>h.1)
    simpa only [X,Jread] using And.intro hsX doc
  have atOne(ε:ℝ)(he:ε∈Ioo (0:ℝ) δ):=
    (price ε (nearO he)).2.2.2 1 ⟨zero_le_one,le_rfl⟩
  have hit(ε:ℝ)(he:ε∈Ioo (0:ℝ) δ)(x:V₃)(hx:x∈U)(hw:jf ε x∈W):
       X ε (jf ε x)=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source:=by
    have h₀:=(hroof ε (nearH he)).2.2 x hx
    have theta:=((room hw.1).1).2
    change B.Φ (k.symm (x 1,x 2),(-1)*(x 0*w ε x))∈k.source at theta
    rw [neg_one_mul] at theta
    exact ⟨h₀.2.2 theta,h₀.2.1⟩
  have height(γ:ℝ)(hγ:γ∈Ioo (0:ℝ) 1):∃C≥0,∃δ₀>0,∀ε∈Ioo (0:ℝ) δ₀,∀x∈U,|w ε x|≤C*ε^γ:=by
    obtain ⟨δ₀,d₀,C,Cp,rate⟩:=values (1-γ) (sub_pos.mpr hγ.2) (sub_lt_self _ hγ.1)
    refine ⟨C,Cp,δ₀,d₀,?_⟩
    intro ε he x hx
    have pay:=(rate ε he (x 0) (Ioo_subset_Icc_self hx.1) (k.symm (x 1,x 2))).2.2.1
    simpa only [sub_sub_cancel] using pay
  obtain ⟨r,rp,rU,m,mp,θ,θp,θδ,live,rate⟩:=c30rTod6_the_same_old_unit_metric_and_original_Jacobi_graph_force_every_fixed_alpha_spatial_jet_from_its_own_subcritical_height_prices
    N Qe u X (N.product (0,e.symm (b+1,j))) w p U W pU pW δ (Real.sqrt t₀) ℓ A₀ A₁ ν dp (Real.sqrt_pos.mpr tp) ℓp A₀p A₁p νp us old (fun ε he=>by
      refine ⟨(source ε he).1,(source ε he).2,?_,?_,?_⟩
      · intro i₁ i₂
        simpa only [X,Jread,idG] using ((atOne ε he).1 i₁ i₂).mono (show (W:Set E)⊆O₀ from fun _ h=>h.1)
      · intro i₁ i₂ n hn z hz
        simpa only [X,Jread,idG] using (atOne ε he).2.1 i₁ i₂ n hn z hz.1
      · intro z hz
        obtain ⟨neg,sy,iso,tim,clk,mpr,inv,_⟩:=(atOne ε he).2.2 z hz.1
        have clock:(Real.sqrt t₀)^2≤ -(restMassActualNativeSpacetimeTensorPull ((originalChargedScaledCorotatingEvent J j B.Γ B.Φ ε)∘Ψ) (c30rGlobalSharpTensor Qe 1) z 0 0):=by
          rw [Real.sq_sqrt tp.le];linarith only [tim]
        simpa only [X,Jread,idG] using And.intro neg (And.intro sy (And.intro iso (And.intro clock (And.intro clk (And.intro mpr inv)))))) (fun n a₁ b₁=>by
       obtain ⟨C,Cp,pr⟩:=jets n a₁ b₁
       exact ⟨C,Cp,fun ε he z hz=>by simpa only [X,Jread,idG] using (pr ε (nearJ he) z hz.2).2⟩)
      (fun ε he=>⟨(hroof ε (nearH he)).2.1,fun x hx hw=>⟨q ε x,(hit ε he x hx hw).1⟩⟩) height
  exact ⟨r,rp,m,mp,θ,θp,(fun ε he x hx=>by
    have narrow:ε∈Ioo (0:ℝ) δ:=⟨he.1,he.2.trans_le θδ⟩
    have liveₓ:=live ε he x hx
    obtain ⟨eq,es⟩:=hit ε narrow x (rU hx) liveₓ.1
    exact ⟨eq,es,(source ε narrow).1.contMDiffAt (W.isOpen.mem_nhds liveₓ.1),liveₓ.2⟩),rate⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_old_Jacobi_section_on_the_same_counted_charged_Gaussian_has_its_true_full_subcritical_fixed_alpha_jet_and_physical_clock
