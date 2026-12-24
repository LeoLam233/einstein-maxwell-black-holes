import C30RTod5TheSameActualNormalizedExtremeEndOfTheNativeOldBookPaysItsWholeOriginalLogarithmicJacobiLapseTraceR4
import C30RTod5TheSameActualChargedExtremeMetricOnEveryPositiveRatioPaysItsFullJointScaleAndParameterTwoJetAndTemporalReservesR3
import C30RTod5TheSameExtremeFixedAlphaPhysicalWriterPaysEveryMetricClockAndKillingLegPriceOnItsTrueOpenRoomAtEveryCanonicalParameter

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
theorem c30rTod5_one_original_charged_extreme_angular_room_produces_the_same_actual_fixed_alpha_ambient_jet_clock_and_killing_reserves_for_every_canonical_parameter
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
    ∃r>0,∃η>0,∃B≥0,∃B₁≥0,∃ν>0,∃l>0,∃m>0,∃D₀≥0,
      let U₁:=ball z r
      U₁⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1) ∧
      p 0=1 ∧ (p 1,p 2)=a i ∧
      ∀ε∈Ioo (0:ℝ) η,
        ContMDiffOn NativeSpaceTimeModel STModel ∞ (Xα ε) U₁ ∧ MapsTo (Xα ε) U₁ H.outside ∧
        ∀s∈Icc (0:ℝ) 1,
        (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε s z i j) U₁) ∧
        (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈U₁,‖iteratedFDeriv ℝ n (fun w=>G ε s w i j) z‖≤B)∧
        ∀z∈U₁,(G ε s z).det≤ -ν ∧ (G ε s z).transpose=G ε s z ∧
          (∃L:E≃L[ℝ]E,∀v w,chartB (G ε s) z v w=graphMinkowskiPair (L v) (L w)) ∧
          G ε s z 0 0≤ -m ∧ l≤graphActualClockSquare (G ε s) (axisRead 0) z ∧
          graphMatrixPrice (G ε s z)⁻¹ B₁ ∧ ‖(G ε s z)⁻¹‖≤B₁ ∧
          mfderiv NativeSpaceTimeModel STModel (Xα ε) z (Tα ε z)=H.T (Xα ε z) ∧
          |Tα ε z 0|≤ε ∧ ‖Tα ε z‖≤D₀:=by
  classical
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  obtain ⟨x,hx⟩:=c.property
  have cx:connectedComponent x=c.val:=hx
  have gp₀:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ gp₀.2.1)
  letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
  letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ gp₀.2.2.1)
  letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥c.val)
  letI:MeasurableSpace ↥c.val:=borel _
  letI:BorelSpace ↥c.val:=⟨rfl⟩
  intro J A Γ W Φ complete event i a p z Ψ Ψi X σ gen T₀ Tα Xα G
  have σ2:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have all:=complete
  obtain ⟨rooms,gs,gp,pde,bal,pinv,rad,rW,φS,φ0,φcurve,φadd,φΓ,φiso,φper,φmodel,comm,wr⟩:=all
  have ai:i∈a.source:=mem_chart_source Ω i
  have aS:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)
  have aiS:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)
  let ρ:=(A i).d/2
  have ρp:0<ρ:=half_pos (A i).positive.2
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let Uraw:=π ⁻¹' (Ioo (1/2:ℝ) 2×ˢball (a i) ρ)
  let Kraw:=Icc (1/2:ℝ) 2×ˢclosedBall (a i) ρ
  have Uo:IsOpen Uraw:=(isOpen_Ioo.prod isOpen_ball).preimage π.continuous
  have Kc:IsCompact Kraw:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have Ksub:Kraw⊆Ioo (0:ℝ) 3×ˢball (a i) (A i).d:=by
    intro w h
    exact ⟨⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1.1,h.1.2.trans_lt (by norm_num)⟩,
      closedBall_subset_ball (half_lt_self (A i).positive.2) h.2⟩
  have KU:Uraw⊆π ⁻¹' Kraw:=fun z h=>⟨Ioo_subset_Icc_self h.1,ball_subset_closedBall h.2⟩
  obtain ⟨r,rp,kr,Kpc,Lc,LU,φU,pW,p0,pA⟩:=
    c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image
      a Φ φS aS aiS φ0 φadd i ai ρ ρp
  let W₁:=ball z r
  let K:=closedBall z r
  let L:=Ψ '' K

  obtain ⟨η₀,η₀p,ν₀,ν₀p,l₀,l₀p,Bt,Bt0,raw,rawJ⟩:=
    c30rTod5_the_same_registered_extreme_Gaussian_packet_pays_the_original_open_raw_physical_view_inverse_clock_and_full_metric_two_jets_before_the_alpha_change
      R c up T tp per D ch u V N model write A Γ W Φ complete i Kraw Uraw 3 (by norm_num) Kc Uo Ksub KU
  obtain ⟨η₁,η₁p,ν,νp,l,lp,m,mp,Bq,Bq0,allQ⟩:=
    c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
      adm Qe aeq beq teq R c up per T tp D ch u V N model cycles A rooms Γ gs gp pde rad
      W Φ rW φS φ0 φcurve φadd φΓ φiso φper pinv comm φmodel write trace event limits i Kraw Kc
      (fun p hp=>⟨(Ksub hp).1.1,(Ksub hp).2⟩)
  let η:=min η₀ η₁
  have ηp:0<η:=lt_min η₀p η₁p
  have e₀{ε:ℝ}(ep:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) η₀:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have e₁{ε:ℝ}(ep:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) η₁:=⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
  let C:=max Bt Bq
  have C0:0≤C:=Bt0.trans (le_max_left _ _)
  have φmap:MapsTo Ψ K L:=fun w hw=>mem_image_of_mem Ψ hw
  have phys(ε:ℝ)(ep:ε∈Ioo (0:ℝ) η)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(w:E)(hw:w∈K):
      let p':=Ψ w
      let v:=c30rTod5CanonicalTravelSlots w
      let β:=Φ (a.symm v.2.2,-(v.2.1*v.1))
      let W':Ω:=mfderiv I₂ I₂ a β (W β)
      let t:=originalSharpExtremeTimeMinusDriftTangent v.2.1 W'
      let k:=mfderiv NativeSpaceTimeModel STModel (X ε) p' t
      c30rGlobalSharpTensor Qe s (X ε p') k k≤ -m:=by
    intro p' v β W' t k
    have up':p'∈Uraw:=LU (φmap hw)
    have Kp:π p'∈Kraw:=KU up'
    have head:c30rTod5CanonicalTravelSlots p'=(v.1,v.2.1,a β):=by
      change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm
        (v.1,v.2.1,a (Φ (a.symm v.2.2,(-1:ℝ)*(v.2.1*v.1)))))=_
      rw [c30rTod5CanonicalTravelSlots.apply_symm_apply,neg_one_mul]
    have col:(axisRead 1 p',chargedGaussianAngleProjection p')=(v.2.1,a β):=congrArg Prod.snd head
    have radial:axisRead 1 p'=v.2.1:=by
      have projEq:=congrArg (fun q:ℝ×Ω=>q.1) col
      change axisRead 1 p'=v.2.1 at projEq
      exact projEq
    have foot:chargedGaussianAngleProjection p'=a β:=by
      have projEq:=congrArg (fun q:ℝ×Ω=>q.2) col
      change chargedGaussianAngleProjection p'=a β at projEq
      exact projEq
    have Hb:β∈a.source:=by simpa only [β,v,neg_one_mul] using (kr hw).2
    have Hβ:a β∈ball (a i) (A i).d:=by
      have iK:=(Ksub Kp).2
      change chargedGaussianAngleProjection p'∈ball (a i) (A i).d at iK
      rw [foot] at iK
      exact iK
    have γ:W'=chargedNativePhysicalDriftVector (A i).A (Γ∘a.symm) (a β):=rW i β Hb Hβ

    have q:=
      (allQ ε (e₁ ep) s ss p' Kp).2.2.1
    change c30rGlobalSharpTensor Qe s (X ε p') (mfderiv NativeSpaceTimeModel STModel (X ε) p'
      (originalSharpExtremeTimeMinusDriftTangent (axisRead 1 p') (chargedNativePhysicalDriftVector (A i).A (Γ∘a.symm) (chargedGaussianAngleProjection p'))))
      (mfderiv NativeSpaceTimeModel STModel (X ε) p'
      (originalSharpExtremeTimeMinusDriftTangent (axisRead 1 p') (chargedNativePhysicalDriftVector (A i).A (Γ∘a.symm) (chargedGaussianAngleProjection p'))))≤ -m at q
    rw [radial,foot] at q
    change c30rGlobalSharpTensor Qe s (X ε p') (mfderiv NativeSpaceTimeModel STModel (X ε) p' (originalSharpExtremeTimeMinusDriftTangent v.2.1 W'))
      (mfderiv NativeSpaceTimeModel STModel (X ε) p' (originalSharpExtremeTimeMinusDriftTangent v.2.1 W'))≤_
    rw [γ]
    exact q
  obtain ⟨B₁,B₁0,B₂,B₂0,δ,δp,B₃,B₃0,ambient⟩:=
    c30rTod5_the_same_actual_extreme_fixed_alpha_material_writer_has_uniform_complete_geometry_on_its_open_room_for_the_whole_original_sharp_band
      H Qe X T₀ a Φ W φS aS aiS φ0 φadd φcurve Uraw W₁ K L Uo isOpen_ball Kpc ball_subset_closedBall LU η ν m l C σ
      ηp νp mp lp C0 σ2 positive kr φmap (fun ε ep=>⟨(raw ε (e₀ ep)).1,(raw ε (e₀ ep)).2.1⟩)
      (fun ε ep s ss=>⟨(fun z zu=>isUnit_iff_ne_zero.mpr
        (((allQ ε (e₁ ep) s ss z (KU zu)).1).trans_lt (neg_lt_zero.mpr νp)).ne),
        fun i j z zu=>((allQ ε (e₁ ep) s ss z (KU zu)).2.2.2 i j).1.contDiffWithinAt⟩)
      (fun ε ep s ss z zl=>let q:=allQ ε (e₁ ep) s ss z (KU (LU zl));⟨q.1,q.2.1⟩)
      (fun ε ep s ss i j n hn z zl=>(((allQ ε (e₁ ep) s ss z (KU (LU zl))).2.2.2 i j).2 n hn).trans (le_max_right _ _))
      phys
      (fun ε ep w hw=>by
        have q:=(raw ε (e₀ ep)).2.2 (Ψ w) (LU (φmap hw))
        exact ⟨q.2.2.1,q.2.2.2.1,q.2.2.2.2.trans (le_max_left _ _)⟩)
  exact ⟨r,rp,η,ηp,B₁,B₁0,B₂,B₂0,δ,δp,l,lp,m,mp,B₃,B₃0,ball_subset_closedBall.trans kr,p0,pA,ambient⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_original_charged_extreme_angular_room_produces_the_same_actual_fixed_alpha_ambient_jet_clock_and_killing_reserves_for_every_canonical_parameter
