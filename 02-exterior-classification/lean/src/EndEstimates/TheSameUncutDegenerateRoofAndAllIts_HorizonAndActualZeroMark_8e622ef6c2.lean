import C30RTod6TheUncutExtremeHorizontalSectionItselfHasEveryTrueFixedAlphaSpatialJetAtAllSubcriticalRatesOnOneAngularBuffer
import C30RTod6OneOriginalChargedGaussianSuppliesTheSamePhysicalHorizonReadersAndAllMetricJetsOfItsOwnUncutExtremeMeasurementHead
import C30RTod6TheSingleAlreadyChosenUncutHorizontalSectionKeepsEveryGenuineSubcriticalHeightPowerOnItsOwnOriginalDegenerateEndsR3
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.StationaryPrimitive Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The scales here all read one global original section in one fixed
angular material coordinate.  Only the cutoff and the constant may vary
with the derivative order and the requested power. -/
def C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
 (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)(J₀:ℝ→↥i.val→M)
 (ch:ChartedSpace Ω ↥i.val)(e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
 (a l₀:ℝ)(w:C30RBase H→ℝ):Prop:=
 letI:=ch
 (∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z) ∧
 ∃tr:↥i.val→ℝ×ℝ×ℝ,(∀y,Tendsto (fun v:ℝ=>let x:=J₀ v y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr y))) ∧
 ∃l≥l₀,∃B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
   C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B ∧
   (∀z>l,∀y,(N.product (0,e.symm (z,y))).val=J₀ z y) ∧
   let sign:=orientedStationaryTime B.up 1
   let rad:=fun d:ℝ=>Real.exp (-d)
   let f:=fun z:ℝ×↥i.val=>sign*w (e.symm z)
   ∃b>max a l,∃h:ℝ×↥i.val→ℝ, ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val)) ∧
     EqOn (h∘(fun z:ℝ×↥i.val=>(z.1,B.Φ (D.P.eval (f z) z.2,rad z.1*f z)))) f (Ioi b×ˢ(univ:Set ↥i.val)) ∧
     (∀d>b,∀ζ:↥i.val,h (d,ζ)=sign*w (e.symm (d,D.P.eval (-h (d,ζ)) (B.Φ (ζ,-(rad d*h (d,ζ))))))) ∧
     ∀i:↥i.val,let k:=chartAt Ω i
       let p:=c30rTod5ExtremeRatioOneSpatialFoot (k i)
       let u:=fun ε (x:SM)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
       ∃R>0,∀ξ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p R,
         ‖iteratedFDeriv ℝ n (u ε) x‖≤c*ε^ξ

set_option maxRecDepth 8192 in
/-- All counted extreme ends of this very section keep their genuine marked generating cap and the scaled spatial rates at every order. -/
theorem c30rTod6_the_same_counted_degenerate_end_keeps_one_original_Gaussian_horizon_and_zero_mark_together_with_its_uncut_final_roof_at_every_subcritical_jet
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:∀i:edgeComponents R.sectionSet,ℝ→↥i.val→M)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (q₀:C30RBase H)(w:C30RBase H→ℝ)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (nA:N.electric=adm.electric)(nB:N.magnetic=adm.magnetic)(nΨ:N.twist=adm.twist)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (cw:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;ContMDiff CutModel RModel ∞ w)
    (laws:∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q))
    (paid:C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF q₀ w):
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃time:M→ℝ,ContMDiffOn STModel RModel ∞ time H.outside ∧ (∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p)) ∧
   ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        ∀i:I,κ i=0→C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd H N adm Qe R P i (D i) (J₀ i) (U i).charted (U i).chart (U i).low (a (some i)) w:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  obtain ⟨A₁,a₁,κ₁,logs₁,X₁,phase₁,own₁,heights₁⟩:=
    c30rTod6_the_very_same_uncut_horizontal_section_inherits_every_subcritical_original_extreme_height_power_from_its_own_shrinking_physical_roots H N adm Qe R P D old e U J₀ eAF q₀ w paid
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,rooms,depth,srcAF,rdAF,tS,tRead,zeroN,man,kp,dom,mc,X,phase,G,tr,own,ins,limits,_⟩:=paid
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI(i:I):CompactSpace (Y i):=cp i
  letI(i:I):ChartedSpace Ω (Y i):=(U i).charted
  letI(i:I):IsManifold I₂ ∞ (Y i):=(U i).manifold
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  letI(i:I):PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (conn i).isPreconnected
  letI(i:I):SecondCountableTopology (Y i):=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=Y i)
  have sep:Pairwise (Disjoint on (fun j:Idx=>(B.log j).source)):=by
    intro x y neq;change Disjoint (B.log x).source (B.log y).source;rw [←rooms x,←rooms y];exact C.separate x y neq
  have originalCycles(i:I):∀z:NativeChain (Y i) 1,nativeDel1 (Y i) z=0→∃v:NativeChain (Y i) 2,nativeDel2 (Y i) v=z:=by
    let base(j:Idx):ℝ:=max (C.start j) (B.base j)
    let b(j:Idx):ℝ:=max (C.start j) (max (B.base j) (a j))+(0:ℕ)+1
    let c(j:Idx):ℝ:=b j+1+Real.log 8+1
    obtain ⟨φ,p,v,Z,A,Rc,height,_⟩:=dom.1 0
    have deeper(j:Idx):base j<c j:=by
      have hb:base j≤b j:=max_le (height j).1 (height j).2.2.le
      have logp:0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
      exact hb.trans_lt (by dsimp only [c];linarith only [logp])
    have high(j:Idx)(d:ℝ)(jd:base j<d):IsClosed {q:Q|q∈(B.log j).source ∧ d≤(B.log j q).1}:=by
      change IsClosed ((B.log j).source∩(fun q=>(B.log j q).1) ⁻¹' Ici d)
      rw [←rooms j,←depth j]
      exact C.closedHigh j d ((le_max_left _ _).trans jd.le)
    have oldCut:IsCompact (⋃j,originalNativeLogStrictDepth (B.log j) (c j))ᶜ:=by
      change IsCompact (c30rTod5SameOriginalCut B.log c)
      exact Z.compactCut
    obtain ⟨y,hy⟩:=(conn i).nonempty
    exact the_actual_old_Doc_and_its_literal_finite_log_roster_pay_every_one_cycle_of_each_original_angular_label_before_any_sphere_assumption
      H τ N B.log B.base base c B.target (fun j=>le_max_right _ _) deeper high
      sep oldCut (some i) ⟨y,hy⟩
  have positive(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (gap x hx)).1,(c30rGlobalSharpPrices Qe s ss x (gap x hx)).1⟩
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=A₁.ch
  letI(i:I):ChartedSpace Ω (Y i):=A₁.ch (some i)
  refine ⟨T,tS,tRead,A₁,a₁,κ₁,logs₁,X₁,phase₁,own₁,?_⟩
  intro i zero
  let l:=max (a₁ (some i)) (a (some i))
  have limAdm(y:Y i):Tendsto (fun v:ℝ=>let x:=J₀ i v y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr i y)):=by
    simpa only [aQ,bQ,ψQ] using limits i y
  have get:∀χ:ChartedSpace Ω (Y i),χ=(U i).charted→letI:=χ
        ∀(Y₁:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(ph:C30RTod5ActualCommonCapAngularPhase Y₁)(ag:Y i→OpenPartialHomeomorph (Y i) Ω),
        OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a₁ (some i)) χ 0 Y₁ ph ag→
        C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd H N adm Qe R P i (D i) (J₀ i) (U i).charted (U i).chart (U i).low (a₁ (some i)) w:=by
    rintro χ rfl Y₁ ph ag chosen
    letI:ChartedSpace Ω (Y i):=(U i).charted
    letI:IsManifold I₂ ∞ (Y i):=(U i).manifold
    have deeper:OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
        adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t l (U i).charted 0 Y₁ ph ag:=by
      rcases chosen with ord|full|miss
      · obtain ⟨up,t,u₁,V,N₁,model,tp,per,angle,raw,z⟩:=ord
        rcases z with ex|pos
        · exact Or.inl ⟨up,t,u₁,V,N₁,model,tp,per,angle,raw,Or.inl ex⟩
        · exact False.elim (lt_irrefl (0:ℝ) pos.1)
      · obtain ⟨bc,v,h,emb,η,g,rooms,kpos,_⟩:=full
        exact False.elim (lt_irrefl (0:ℝ) kpos)
      · obtain ⟨η,g,rooms,kpos,_⟩:=miss
        exact False.elim (lt_irrefl (0:ℝ) kpos)
    obtain ⟨head,_,origGeo,prices⟩:=c30rTod6_the_actual_counted_original_extreme_cap_keeps_all_its_genuine_charged_Gaussian_and_horizon_screen_readers_on_the_same_all_jet_measurement_head
       adm N Qe aQ bQ ψQ nA nB nΨ R P i (D i) old (U i) (e i) (J₀ i) l (tr i) limAdm
       (fun z hz=>zeroN i z ((le_max_right _ _).trans_lt hz)) positive Y₁ ph ag deeper (originalCycles i)
    have height(β:ℝ)(bp:0<β)(b1:β<1):∃b c:ℝ,0≤c ∧ ∀q∈(U i).chart.source,b≤((U i).chart q).1→|w q|≤c+(1+32*β)*(Real.exp (-((U i).chart q).1))^(-β):=by
      obtain ⟨b,c,_,cp,h⟩:=heights₁ i zero β bp b1
      exact ⟨b,c,cp,h⟩
    have rates:=c30rTod6_the_same_actual_uncut_extreme_section_has_all_true_scaled_fixed_alpha_derivatives_at_every_subcritical_rate_without_a_new_limit_graph
        N Qe T tRead (U i).chart (D i).P l (U i).low head (U i).target w gap (U i).smooth.2 cw laws height prices
    exact ⟨originalCycles i,tr i,limAdm,l,le_max_left _ _,head,origGeo,fun z hz=>zeroN i z ((le_max_right _ _).trans_lt hz),rates⟩
  apply get (A₁.ch (some i)) (logs₁ i).2 (X₁ i) (phase₁ i) (A₁.angle (some i))
  simpa only [zero] using own₁ i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_counted_degenerate_end_keeps_one_original_Gaussian_horizon_and_zero_mark_together_with_its_uncut_final_roof_at_every_subcritical_jet
