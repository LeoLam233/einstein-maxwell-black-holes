import C30RTod6TheActualOldJacobiSectionOnTheVerySameOriginalChargedGaussianHasAllFixedAlphaHeightJetsAndTheirSameTruePhysicalEvent
import C30RTod6TheSameOldAndHorizontalSectionsKeepOneActualMixedEndRosterWithBothAllPowerExtremeHeightsAndAllTruePhysicalFiniteCollars
import C30RTod6TheSameUncutDegenerateRoofAndAllItsSpatialJetsCarryTheirOwnOriginalChargedHorizonAndActualZeroMark
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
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

local notation "V₃" => SpaceModel
local notation "I₃" => (RModel.prod I₂)
open Metric
/-- Both graphs retain their real physical clocks and derivatives on this one
charged Gaussian. The old graph is evaluated in the original metric. -/
def C30RTod6BothActualOriginalClockRoofsAreMeasuredOnOneCountedChargedGaussian
   (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
   (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
   (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
   (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)
   (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)
   (ch:ChartedSpace Ω ↥i.val)(a l:ℝ)(u w:C30RBase H→ℝ):Prop:=
   letI:=ch
   ∃B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
   C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B ∧
   (    let σ:=orientedStationaryTime B.up 1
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
          ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ) ∧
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

set_option maxRecDepth 16384 in
/-- A single roster supplies the actual finite collars and both native sections on each truly degenerate end. -/
theorem c30rTod6_one_original_marked_roster_controls_each_positive_horizon_and_both_actual_maximal_graphs_in_each_single_charged_extreme_Gaussian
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
    (q₀:C30RBase H)(wOld w:C30RBase H→ℝ)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(tQ:adm.twist=Qe.ψ)
    (oldGood:letI : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
             letI : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
             ContMDiff CutModel RModel ∞ wOld ∧
               ∀p,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H wOld p))
    (phys:∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)(cw:Continuous w)
    (paid:C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies H N adm Qe R P D old e U J₀ eAF q₀ wOld w)
    (good:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;
      ContMDiff CutModel RModel ∞ w ∧
      ∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)):
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃T:M→ℝ,ContMDiffOn STModel RModel ∞ T H.outside ∧ (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
    ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,0≤κ i) ∧ (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)) (tr:∀i:I,Y i→ℝ×ℝ×ℝ),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,C30RTod6OriginalZeroClockAndTraceAtOneRim H N Qe (U i).chart (J₀ i) (a (some i)) (tr i)) ∧
        (∀i:I,C30RTod6ActualRimLabelHasAllItsOneCycleFillers (Y i)) ∧
        (∀i:I,0<κ i→C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe
            (B.ch (some i)) (B.log (some i)) (U i).chart (D i).P (phase i).action (phase i).ang (κ i) (a (some i)) w) ∧
         (∀i:I,κ i=0→C30RTod6BothActualOriginalClockRoofsAreMeasuredOnOneCountedChargedGaussian H N Qe R P i (D i)
             (U i).chart (J₀ i) (U i).charted (U i).low (a (some i)) wOld w):=by
  classical
  let Q:=C30RBase H
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  obtain ⟨T,tS,read,B,a,κ,kp,logs,X,phase,tr,own,clock,cycles,pos,h₁,h₀⟩:=
    c30rTod6_one_original_roster_of_the_same_unit_and_uncut_sections_keeps_every_genuine_positive_collar_and_both_actual_extreme_height_rates
      H N adm Qe R P D old e U J₀ eAF q₀ wOld w qa qb qψ phys raw cw paid good
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  refine ⟨T,tS,read,B,a,κ,kp,logs,X,phase,tr,own,clock,cycles,pos,?_⟩
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  intro i zi
  obtain ⟨y,hy⟩:=i.property
  have geo:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 y
  have cx:connectedComponent y=i.val:=hy
  letI:CompactSpace (Y i):=isCompact_iff_compactSpace.mp (cx ▸ geo.2.1)
  letI:Nonempty (Y i):=⟨⟨y,cx ▸ mem_connectedComponent⟩⟩
  letI:PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (cx ▸ geo.2.2.1.isPreconnected)
  have limAdm(y:Y i):Tendsto (fun v:ℝ=>let x:=J₀ i v y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr i y)):=by
    simpa only [aQ,bQ,tQ] using (clock i).2 y
  have realPos(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (raw x hx)).1,(c30rGlobalSharpPrices Qe s ss x (raw x hx)).1⟩
  have get:∀χ:ChartedSpace Ω (Y i),χ=(U i).charted→letI:=χ
         ∀(Y₁:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(ph:C30RTod5ActualCommonCapAngularPhase Y₁)(ag:Y i→OpenPartialHomeomorph (Y i) Ω),
         OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
           adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i)) χ 0 Y₁ ph ag→
         C30RTod6BothActualOriginalClockRoofsAreMeasuredOnOneCountedChargedGaussian H N Qe R P i (D i)
           (U i).chart (J₀ i) (U i).charted (U i).low (a (some i)) wOld w:=by
    rintro χ rfl Y₁ ph ag chosen
    letI:ChartedSpace Ω (Y i):=(U i).charted
    letI:IsManifold I₂ ∞ (Y i):=(U i).manifold
    letI:SecondCountableTopology (Y i):=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=Y i)
    obtain ⟨head,_,geometry,prices⟩:=c30rTod6_the_actual_counted_original_extreme_cap_keeps_all_its_genuine_charged_Gaussian_and_horizon_screen_readers_on_the_same_all_jet_measurement_head
      adm N Qe aQ bQ tQ (qa.trans aQ.symm) (qb.trans bQ.symm) (qψ.trans tQ.symm) R P i (D i) old (U i) (e i) (J₀ i) (a (some i)) (tr i) limAdm (clock i).1 realPos Y₁ ph ag chosen (cycles i)
    have height (t:Q→ℝ)(hh:C30RTod6TrueOriginalHeightPowersAtOneUnchangedRim (U i).chart (a (some i)) t)(β:ℝ)(bp:0<β)(b1:β<1):
        ∃b c:ℝ,0≤c ∧ ∀q∈(U i).chart.source,b≤((U i).chart q).1→|t q|≤c+(1+32*β)*(Real.exp (-((U i).chart q).1))^(-β):=by
      obtain ⟨b,c,_,cp,h⟩:=hh β ⟨bp,b1⟩
      exact ⟨b,c,cp,h⟩
    refine ⟨head,geometry,?_,?_⟩
    · exact c30rTod6_the_actual_old_Jacobi_section_on_the_same_counted_charged_Gaussian_has_its_true_full_subcritical_fixed_alpha_jet_and_physical_clock
         adm N Qe aQ bQ tQ R P i (D i) (U i).charted (U i).manifold (U i).chart (J₀ i) (tr i) (a (some i)) (U i).low T read
         (U i).target (cycles i) limAdm wOld raw head geometry (U i).smooth.2 oldGood.1 oldGood.2 (height wOld (h₁ i zi))
    · exact c30rTod6_the_same_actual_uncut_extreme_section_has_all_true_scaled_fixed_alpha_derivatives_at_every_subcritical_rate_without_a_new_limit_graph
        N Qe T read (U i).chart (D i).P (a (some i)) (U i).low head (U i).target w raw (U i).smooth.2 good.1 good.2 (height w (h₀ i zi)) prices
  apply get (B.ch (some i)) (logs i).2 (X i) (phase i) (B.angle (some i))
  simpa only [zi] using own i
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_original_marked_roster_controls_each_positive_horizon_and_both_actual_maximal_graphs_in_each_single_charged_extreme_Gaussian
