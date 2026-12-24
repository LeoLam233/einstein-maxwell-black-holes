import C30RTod6TheActualOldJacobiSectionOnTheVerySameOriginalChargedGaussianHasAllFixedAlphaHeightJetsAndTheirSameTruePhysicalEvent
import C30RTod6TheVerySameOriginalKillingColumnInAFixedAlphaExtremeChartHasItsTrueLinearScaleErrorAndAllItsUniformAmbientJets
import C30RTod6OneChargedPhysicalHorizonControlsEachGenuineErnstPowerAndItsFullFixedAlphaSpatialAndTimeJetBeforeTakingTheMovingGraph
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


/-- The same stationary vector in the actual fixed-alpha room, before any graph is inserted. -/
noncomputable def c30rTod6MeasuredOriginalKillingColumnOnThisFixedAlphaWriter
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {e:OpenPartialHomeomorph Q (ℝ×C)} {rot:StationaryFlow C}{l:ℝ}
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)(j:C)(ε:ℝ)(z:E):E:=
    let a:=chartAt Ω j
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a B.Φ (-1)
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a B.Φ (-(-1:ℝ))
    let σ:=orientedStationaryTime B.up 1
    let gen:=fun t:Ω=>fderiv ℝ (fun w:ℝ×Ω=>a (rot.eval (orientedStationaryTime B.up w.1) (a.symm w.2))) (0,t) (1,0)
    let raw:=fun (v:E)=>(ε*σ) • eAxis 0+(gen (chargedGaussianAngleProjection v)).1 • eAxis 2+(gen (chargedGaussianAngleProjection v)).2 • eAxis 3
    fderiv ℝ Ψi (Ψ z) (raw (Ψ z))

set_option maxRecDepth 8192 in
/-- All the inputs concerning the ambient metric, both genuine Ernst weights
and the actual stationary generator are obtained on one room of the original
charged cap. No lapse or graph is chosen in this statement. -/
theorem c30rTod6_one_charged_physical_head_supplies_the_same_actual_stationary_column_and_all_ambient_jet_bounds_for_each_of_its_two_graphs
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ∀s∈Icc (0:ℝ) 1,∀j:↥i.val,
    let k:=chartAt Ω j
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
    let X:=fun ε=>originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ ε ∘ Ψ
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
    let T:=c30rTod6MeasuredOriginalKillingColumnOnThisFixedAlphaWriter B j
    let a:=fun ξ ε (z:E)=>(c30rGlobalL Qe s (X ε z))^ξ
    ∃O:Opens E,actualAxisRepack.symm (0,p)∈O ∧ ∃η>0,∃A>0,∃ν>0,∃c>0,∀ε∈Ioo (0:ℝ) η,
      ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) O ∧ MapsTo (X ε) O H.outside ∧
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) O) ∧
      ContDiffOn ℝ ∞ (T ε) O ∧ (∀ξ:ℝ,ContDiffOn ℝ ∞ (a ξ ε) O) ∧
      (∀z∈O,(G ε z).det≤ -ν ∧ (G ε z).transpose=G ε z ∧ ‖(G ε z)⁻¹‖≤A ∧
        mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z) ∧
        |T ε z 0|≤ε ∧ 0<c30rGlobalL Qe s (X ε z) ∧ c≤ -((G ε z)⁻¹ 0 0) ∧ G ε z 0 0<0) ∧
      ∀K:Set E,IsCompact K→K⊆O→∀n:ℕ,∀ξ:ℝ,∃C≥0,∀ε'∈Ioo (0:ℝ) η,∀y∈K,
        (∀i j:Ix4,‖iteratedFDeriv ℝ n (fun z=>G ε' z i j) y‖≤C) ∧
        ‖iteratedFDeriv ℝ n (T ε') y‖≤C ∧ ‖iteratedFDeriv ℝ n (a ξ ε') y‖≤C:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  intro B geom s hs j k p Ψ X G T a
  obtain ⟨T₀,fun₀,V₀,n₀,Tp,per,model,A,Jread,complete⟩:=geom
  let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if B.up then H else H.horizonTimeReverse).actualExpBase (V₀ y,r • n₀ y)
  have angular:=complete
  obtain ⟨Arooms,gs,gp,pde,_,iP,rad,wr,φS,φ₀,wI,φa,iΦ,gram,perΦ,actual,comm,write⟩:=angular
  have pos(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (gap x hx)).1,(c30rGlobalSharpPrices Qe s ss x (gap x hx)).1⟩
  have native:=c30rTod5_one_original_charged_extreme_angular_room_has_a_true_buffered_fixed_alpha_spacetime_room_with_uniform_metric_and_comparison_cube_root_through_zero
      adm Qe aQ bQ ψQ R i B.up T₀ Tp ⟨T₀,Tp,per⟩ D ch fun₀ V₀ n₀ model cycles J₀ tr trace pos A B.Γ B.W B.Φ complete (Eventually.of_forall write)
  have all:=C30RSeatEnds.c30rTod6_each_actual_charged_Gaussian_pays_its_full_fixed_alpha_model_remainder_and_all_ambient_derivatives_for_the_same_chosen_original_parameter
    adm Qe aQ bQ ψQ R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ tr (Eventually.of_forall write) trace s hs
  have weights:=C30RSeatEnds.c30rTod6_each_original_Ernst_power_on_one_actual_fixed_alpha_extreme_writer_pays_its_true_model_error_and_all_ambient_derivatives_at_each_original_parameter
    adm Qe aQ bQ ψQ R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ tr (Eventually.of_forall write) trace s hs
  obtain ⟨O₀,η,A₀,A₁,ν,ℓ,t₀,D₀,L₀,ηp,A₀p,A₁p,νp,ℓp,tp,_,_,pO,room,p0,pq,price⟩:=native j
  obtain ⟨O₁,pO₁,δj,δjp,jets⟩:=all j
  obtain ⟨O₂,pO₂,δa,δap,weight⟩:=weights j
  obtain ⟨roomOpen,timeSmooth,axisSmooth,split,timed⟩:=
    c30rTod6_the_identical_original_Killing_field_in_its_fixed_alpha_extreme_coordinates_has_its_smooth_angular_limit_in_every_ambient_derivative
        N Qe e D.P l B j
  let O:=O₀⊓(O₁⊓O₂)
  let η':=min (min η δj) (min δa 1)
  have ep:0<η':=lt_min (lt_min ηp δjp) (lt_min δap one_pos)
  have pre{ε:ℝ}(h₁:ε∈Ioo (0:ℝ) η'):ε∈Ioo (0:ℝ) η ∧ ε∈Ioo (0:ℝ) δj ∧ ε∈Ioo (0:ℝ) δa ∧ ε∈Icc (0:ℝ) 1:=
    ⟨⟨h₁.1,h₁.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,⟨h₁.1,h₁.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩,
      ⟨h₁.1,h₁.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,⟨h₁.1.le,h₁.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  have in₀:(O:Set E)⊆O₀:=fun _ z=>z.1
  have in₂:(O:Set E)⊆O₂:=fun _ z=>z.2.2
  have inRoom:(O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom k B.Φ (-1):=fun _ z=>(room z.1).1
  refine ⟨O,⟨pO,pO₁,pO₂⟩,η',ep,max 1 A₁,lt_of_lt_of_le one_pos (le_max_left _ _),ν,νp,ℓ,ℓp,?_⟩
  intro ε hε
  have live:=price ε (pre hε).1
  have priceG:=live.2.2.2 s hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [X,Jread] using live.1.mono in₀
  · simpa only [X,Jread] using live.2.1.mono_left in₀
  · intro i₁ i₂
    simpa only [G,X,Jread] using (priceG.1 i₁ i₂).mono in₀
  · change ContDiffOn ℝ ∞ _ _
    have reg:ContDiffOn ℝ ∞ (T 0+ε • (fun z=>fderiv ℝ (c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-(-1:ℝ))) (Ψ z) (orientedStationaryTime B.up 1 • eAxis 0))) O:=
      (timeSmooth.mono inRoom).add (contDiffOn_const.smul (axisSmooth.mono inRoom))
    have same:T ε=T 0+ε • (fun z=>fderiv ℝ (c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-(-1:ℝ))) (Ψ z) (orientedStationaryTime B.up 1 • eAxis 0)):=split ε
    rw [same];exact reg
  · intro ξ
    simpa only [a,X,Ψ,k,Jread,Function.comp_apply] using ((weight ξ).1 ε (pre hε).2.2.1).mono in₂
  · intro z hz
    obtain ⟨neg,sy,iso,tim,clk,mpr,inv,push,leg,tb,lp,rest⟩:=priceG.2.2 z hz.1
    have hh:ℓ≤ -((G ε z)⁻¹ 0 0):=by
      rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at clk
      simpa only [G,X,Ψ,k,Jread] using clk
    refine ⟨?_,?_,?_,?_,?_,?_,hh,?_⟩
    · simpa only [G,X,Ψ,k,Jread] using neg
    · simpa only [G,X,Ψ,k,Jread] using sy
    · simpa only [G,X,Ψ,k,Jread] using inv.trans (le_max_right 1 A₁)
    · change mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z)
      have hX:X ε=(originalChargedScaledCorotatingEvent J j B.Γ B.Φ ε)∘Ψ:=by simp only [X,Jread,J]
      rw [hX]
      exact push
    · exact leg
    · simpa only [X,Ψ,k,Jread,Function.comp_apply] using lp
    · simpa only [G,X,Ψ,k,Jread] using tim.trans_lt (neg_lt_zero.mpr tp)
  · intro K Kc KO n ξ
    choose b bp bb using jets n
    obtain ⟨ct,ctp,ctb⟩:=timed K Kc (KO.trans inRoom) n
    obtain ⟨ca,cap,cab⟩:=(weight ξ).2.2 n
    let cg:=∑i:Ix4,∑j:Ix4,b i j
    have cg0:0≤cg:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>bp i j))
    have big(i j:Ix4):b i j≤cg:=(Finset.single_le_sum (fun t _=>bp i t) (Finset.mem_univ j)).trans (Finset.single_le_sum (fun t _=>Finset.sum_nonneg (fun k _=>bp t k)) (Finset.mem_univ i))
    refine ⟨cg+ct+ca,by positivity,?_⟩
    intro t ht y hy
    refine ⟨?_,?_,?_⟩
    · intro i j
      have hh:‖iteratedFDeriv ℝ n (fun z=>G t z i j) y‖≤b i j:=by simpa only [G,X,Jread] using (bb i j t (pre ht).2.1 y (KO hy).2.1).2
      exact hh.trans (by linarith only [big i j,ctp,cap])
    · exact (ctb t (pre ht).2.2.2 y hy).1.trans (by linarith only [cg0,cap])
    · have hh:‖iteratedFDeriv ℝ n (a ξ t) y‖≤ca:=by simpa only [a,X,Ψ,k,Jread,Function.comp_apply] using (cab t (pre ht).2.2.1 y (in₂ (KO hy))).2
      exact hh.trans (by linarith only [cg0,ctp])
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_charged_physical_head_supplies_the_same_actual_stationary_column_and_all_ambient_jet_bounds_for_each_of_its_two_graphs
