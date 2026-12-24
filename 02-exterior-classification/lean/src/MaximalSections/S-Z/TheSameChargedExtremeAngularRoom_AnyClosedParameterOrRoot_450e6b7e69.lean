import C30RTod5TheAlreadySelectedExtremeAngularReaderPaysItsActualFixedAlphaLorentzAndCompleteMetricBudgetForAllCanonicalParametersBeforeAnyCompactFilling
import C30RTod5TheActualSelectedChargedExtremeGaussianKeepsAllThreeOfItsOriginalErnstPotentialsBoundedInEverySmallTrueScaledRatioAtEveryMaterialTime
import C30RTod5OneTrueFixedAlphaExtremeSpacetimeRoomPaysItsUniformOriginalCubeRootAcrossTheEntireClosedDeformationBeforeAnyRoot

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
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
theorem c30rTod5_one_original_charged_extreme_angular_room_has_a_true_buffered_fixed_alpha_spacetime_room_with_uniform_metric_and_comparison_cube_root_through_zero
    {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
    (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)
    (up:Bool)(T:ℝ)(tp:0<T)(per:∃t>0,∀y∈c.val,P t y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (write:ℝ→↥c.val→M)(trace:↥c.val→ℝ×ℝ×ℝ)
    (limits:∀y,Tendsto (fun v:ℝ=>let p:=write v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (trace y)))
    (positive:∀s∈Icc (0:ℝ) 1,∀x∈H.outside,
      0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    (∀ᶠ t in atTop,∀y,write t y=J (Γ y*Real.exp (-t)) (-Real.exp t,Φ (y,t)))→
    ∀i:↥c.val,
    let a:=chartAt Ω i
    let p:V₃:=endUnitAxis 0+(a i).1•endUnitAxis 1+(a i).2•endUnitAxis 2
    let z:=actualAxisRepack.symm (0,p)
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-(-1:ℝ))
    let X:=originalChargedScaledCorotatingEvent J i Γ Φ
    let σ:=orientedStationaryTime up 1
    let gen:=fun t:Ω=>fderiv ℝ (fun w:ℝ×Ω=>a (D.P.eval (orientedStationaryTime up w.1) (a.symm w.2))) (0,t) (1,0)
    let T₀:=fun ε w=>(ε*σ) • eAxis 0+(gen (chargedGaussianAngleProjection w)).1 • eAxis 2+(gen (chargedGaussianAngleProjection w)).2 • eAxis 3
    let Tα:=fun ε w=>fderiv ℝ Ψi (Ψ w) (T₀ ε (Ψ w))
    let Xα:=fun ε=>X ε∘Ψ
    let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (Xα ε) (c30rGlobalSharpTensor Qe s)
    ∃(O:Opens E)(η B B₁ ν l m D₀ L₀:ℝ),0<η ∧ 0≤B ∧ 0≤B₁ ∧ 0<ν ∧ 0<l ∧ 0<m ∧ 0≤D₀ ∧ 1≤L₀ ∧
      z∈O ∧ (O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4 ∧
      p 0=1 ∧ (p 1,p 2)=a i ∧
      ∀ε∈Ioo (0:ℝ) η,
        ContMDiffOn NativeSpaceTimeModel STModel ∞ (Xα ε) O ∧ MapsTo (Xα ε) O H.outside ∧
        (∀z∈O,c30rOriginalF H (Xα ε z)≤1/2) ∧
        ∀s∈Icc (0:ℝ) 1,
        (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε s z i j) O) ∧
        (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈O,‖iteratedFDeriv ℝ n (fun w=>G ε s w i j) z‖≤B)∧
        ∀z∈O,(G ε s z).det≤ -ν ∧ (G ε s z).transpose=G ε s z ∧
          (∃L:E≃L[ℝ]E,∀v w,chartB (G ε s) z v w=graphMinkowskiPair (L v) (L w)) ∧
          G ε s z 0 0≤ -m ∧ l≤graphActualClockSquare (G ε s) (axisRead 0) z ∧
          graphMatrixPrice (G ε s z)⁻¹ B₁ ∧ ‖(G ε s z)⁻¹‖≤B₁ ∧
          mfderiv NativeSpaceTimeModel STModel (Xα ε) z (Tα ε z)=H.T (Xα ε z) ∧
          |Tα ε z 0|≤ε ∧ ‖Tα ε z‖≤D₀ ∧
          0<c30rGlobalL Qe s (Xα ε z) ∧ (c30rGlobalL Qe s (Xα ε z))^(1/3:ℝ)≤L₀:=by
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro J A Γ W Φ complete event i a p z Ψ Ψi X σ gen T₀ Tα Xα G
  obtain ⟨r,rp,η,ηp,B,B0,B₁,B₁0,ν,νp,l,lp,m,mp,D₀,D₀0,comp,rc,ac,paid⟩:=
    c30rTod5_one_original_charged_extreme_angular_room_produces_the_same_actual_fixed_alpha_ambient_jet_clock_and_killing_reserves_for_every_canonical_parameter
      adm Qe aeq beq teq R c up T tp per D ch u V N model cycles write trace limits positive A Γ W Φ complete event i
  obtain ⟨η₁,η₁p,C,C0,pots⟩:=
    c30rTod5_one_actual_charged_extreme_writer_pays_uniform_original_electric_magnetic_and_twist_sizes_on_every_true_small_ratio_window_and_at_all_times
      adm Qe aeq beq teq R c up T per D ch u V N model cycles write A Γ W Φ complete 4 (by norm_num)
  let O:Opens E:=⟨ball z r∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4,
    isOpen_ball.inter (isOpen_Ioo.preimage (axisRead 1).continuous)⟩
  have xo:z∈O:=by
    refine ⟨mem_ball_self rp,?_⟩
    have zr:axisRead 1 z=p 0:=rfl
    change axisRead 1 z∈Ioo (1/4:ℝ) 4
    rw [zr,rc]
    constructor <;> norm_num
  have Oroom:(O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4:=
    fun w hw=>⟨comp hw.1,hw.2⟩
  let η₀:=min η η₁
  have η₀p:0<η₀:=lt_min ηp η₁p
  have narrow(ε:ℝ)(he:ε∈Ioo (0:ℝ) η₀):ε∈Ioo (0:ℝ) η:=
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have spatial(w:E)(hw:w∈O):axisRead 1 (Ψ w)∈Ioo (0:ℝ) 4:=by
    let f:=c30rTod5CanonicalTravelSlots
    let y:=f w
    have eq:f (Ψ w)=(y.1,y.2.1,a (Φ (a.symm y.2.2,-(y.2.1*y.1)))):=by
      change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm
        (y.1,y.2.1,a (Φ (a.symm y.2.2,-1*(y.2.1*y.1)))) )=_
      rw [c30rTod5CanonicalTravelSlots.apply_symm_apply,neg_one_mul]
    have rad:axisRead 1 (Ψ w)=axisRead 1 w:=congrArg (fun v:ℝ×ℝ×Ω=>v.2.1) eq
    rw [rad]
    exact ⟨(by norm_num : (0:ℝ)≤1/4).trans_lt hw.2.1,hw.2.2⟩
  obtain ⟨η₂,η₂p,L₀,L₀p,Lprice⟩:=
    c30rTod5_one_actual_extreme_fixed_alpha_writer_pays_one_original_positive_band_independent_cube_root_bound_for_every_future_comparison_graph
      Qe Xα Tα O η₀ B D₀ C η₀p B0 D₀0 (by
      intro ε ep w hw
      have o:=((paid ε (narrow ε ep)).2.2 1 ⟨zero_le_one,le_rfl⟩)
      have q:=o.2.2 w hw.1
      have coeff(i j:Ix4):|G ε 1 w i j|≤B:=by
        simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using o.2.1 i j 0 (by norm_num) w hw.1
      have L:=pots ε ⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩ i (Ψ w) (spatial w hw)
      have q0:IsUnit (G ε 1 w).det:=isUnit_iff_ne_zero.mpr (q.1.trans_lt (neg_lt_zero.mpr νp)).ne
      exact ⟨q0,q.2.1,q.2.2.1,lp.trans_le q.2.2.2.2.1,coeff,q.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2.2,L.1,L.2.1,L.2.2⟩)
  let δ:=min η η₂
  have δp:0<δ:=lt_min ηp η₂p
  refine ⟨O,δ,B,B₁,ν,l,m,D₀,L₀,δp,B0,B₁0,νp,lp,mp,D₀0,L₀p,xo,Oroom,rc,ac,?_⟩
  intro ε ep
  have r0:=paid ε ⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have sub:(O:Set E)⊆ball z r:=fun w hw=>hw.1
  have Lpriceε:=Lprice ε ⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
  refine ⟨r0.1.mono sub,fun w hw=>r0.2.1 (sub hw),fun w hw=>(Lpriceε w hw).1,?_⟩
  intro s ss
  have k:=r0.2.2 s ss
  refine ⟨fun i j=>(k.1 i j).mono sub,fun i j n hn w hw=>k.2.1 i j n hn w (sub hw),?_⟩
  intro w hw
  have a:=Lpriceε w hw
  have lpos:0<c30rGlobalL Qe s (Xα ε w):=c30rTrueGlobalLPositive Qe s ss _ (a.1.trans_lt (by norm_num))
  obtain ⟨n,H,F,b,c,i,inv,k0,t0,tm⟩:=k.2.2 w (sub hw)
  exact ⟨n,H,F,b,c,i,inv,k0,t0,tm,lpos,a.2 s ss⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_original_charged_extreme_angular_room_has_a_true_buffered_fixed_alpha_spacetime_room_with_uniform_metric_and_comparison_cube_root_through_zero
