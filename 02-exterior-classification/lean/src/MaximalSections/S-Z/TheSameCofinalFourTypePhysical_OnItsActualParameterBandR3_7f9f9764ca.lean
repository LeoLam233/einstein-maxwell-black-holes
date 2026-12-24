import C30RTod5EveryActualCountedExtremeEndPaysItsWholeClosedShoulderOnTheSameCofinalSharpFillingFamily
import C30RTod5TheOneTrueFarHeadAndEachOriginalClosedHarmonicShoulderSelectTheirActualReceivingChartForTheWholePositiveFamilyR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod5RegisteredAllPhysicalShoulderOrbitChart {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod5ActualAllPhysicalShoulderAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod5ActualAllPhysicalShoulderAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle EndY))
set_option maxHeartbeats 0 in
/-- All original shoulders, including the real harmonic end, are paid on one actual cofinal installed family. -/
theorem c30rTod5_the_same_cofinal_installed_cut_pays_its_real_harmonic_and_all_four_counted_physical_closed_shoulders_after_one_early_head
    [Fintype Ix](compact:∀i:Ix,CompactSpace ↥i.val)
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)
    (cyc:∀i:Ix,∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R₀ i)
    (e:∀i:Ix,OpenPartialHomeomorph Q (ℝ×↥i.val))
    (old:ActualGraphNativeLogClockCollars Q Idx)
    (U:∀i:Ix,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:∀i:Ix,ℝ→↥i.val→M)(l:Idx→ℝ)(κ:Ix→ℝ)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (late0:∀i:Ix,(U i).cut≤l (some i))
    (logs:∀i:Ix,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted)
    (zero:∀i:Ix,∀s>l (some i),∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y)
    (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ)
    (lim:∀i:Ix,∀y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (trace (some i) y)))
    (X₀:∀i:Ix,letI:ChartedSpace Ω ↥i.val:=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
    (phase:∀i:Ix,letI:ChartedSpace Ω ↥i.val:=B.ch (some i);C30RTod5ActualCommonCapAngularPhase (X₀ i))
    (choice:∀i:Ix,
      OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
        adm N Qe R₀ F i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (l (some i)) (B.ch (some i)) (κ i) (X₀ i) (phase i) (B.angle (some i)))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (unit:letI:=B.ch;letI (i:Ix):ChartedSpace Ω ↥i.val:=B.ch (some i)
      let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Idx=>k.isSome) trace
      ∀i:Ix,∀y,G'.Γ (some i) 1 y=(X₀ i).Γ y ∧ G'.γ (some i) 1 y=(X₀ i).γ y ∧
        G'.Yfield (some i) 1 y=(X₀ i).Y y ∧ G'.Wfield (some i) 1 y=(X₀ i).W y)
    (inner:letI:=B.ch;letI (i:Ix):ChartedSpace Ω ↥i.val:=B.ch (some i);
      ∀i:Ix,∀y,G.Γ (some i) 1 y=(X₀ i).Γ y ∧ G.γ (some i) 1 y=(X₀ i).γ y ∧
        G.Yfield (some i) 1 y=(X₀ i).Y y)
    (nonneg:∀i:Ix,0≤κ i)
    (unitClock:N.a=1)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (src:(B.log none).source=eAF.source)(written:∀q,(B.log none) q=((eAF q).1,ULift.up (eAF q).2))
    (ast:letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
      let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
      let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
      ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm)
    (outer:letI:=B.ch;∀y,G.γ none 1 y=
      @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
      G.Yfield none 1 y=0 ∧ G.Wfield none 1 y=0)
    (b c:ℕ→Idx→ℝ)(bc:∀n i,b n i+1+Real.log 8<c n i)
    (late:∀i:Ix,Tendsto (fun n=>c n (some i)) atTop atTop)
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (rooms:∀i,(C.room i:Set Q)=(B.log i).source)(reads:∀i,C.depth i=fun q=>(B.log i q).1)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(δ:ℝ)(dp:0<δ)(d1:δ≤1):
    letI:=B.ch
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) trace
    ∃head:ℝ,
    (∀d>head,∀y:Ang none,
       let curve (t:ℝ):M:=(N.product (t,(B.log none).symm (d,y))).val
       H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
    ∀ᶠ n in atTop,
    ∀(φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log (c n)→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
      (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ))),
      (∀i,C.start i≤b n i)→
      (∀i,StrictAnti (φ i) ∧ φ i (b n i)=1 ∧ ∀x,p i x=φ i x)→
      (∀i x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
        p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i)))→
      (∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)→
      (∀i,
        let g:=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
        let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
        R.lo i=g*(if c30rTod5IsOriginalAFLabel i then eps else eps/4) ∧
        R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*eps else 3*eps/4) ∧
        R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps))→
      R.label=Sigma.fst→
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)→
      (P.kind none=.asymptoticallyFlat ∧ P.timeUnits none=N.a ∧ P.gapUnits none=(c30rTod5PhysicalDepthGap true (c n none) (b n none))⁻¹ ∧
        P.scale none=c30rTod5OriginalRatioScale true (c n none))→
      (∀i:Ix,P.kind (some i)= (if κ i=0 then .degenerate else .nondegenerate) ∧
        P.κ (some i)=κ i ∧ P.scale (some i)=c30rTod5OriginalRatioScale false (c n (some i)) ∧
        P.gapUnits (some i)=(c30rTod5PhysicalDepthGap false (c n (some i)) (b n (some i)))⁻¹ ∧
        P.timeUnits (some i)=1)→
      (∀j z,P.Γ j z=G'.capGamma B.angle j z ∧ P.γ j z=G'.capScreen B.angle j z ∧ P.Y j z=G'.capY B.angle j z ∧ P.W j z=G'.capW B.angle j z)→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      ∀ oldSide terminal (h:Idx→ℝ),head≤h none→∀i:Idx,∀s∈Icc δ (1:ℝ),
      ∀x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log (c n)→Q)),
      x.val.2∈R.side i→R.lo i≤X.radius x.val.2.val→X.radius x.val.2.val≤R.hi i→h i≤(B.log i x.val.2.val).1→
      ∃j:Ang i,(B.log i x.val.2.val).2∈(B.angle i j).source ∧
        let C:=A.closedWrittenDoubleCover.repackNative L
        let y:=C.chart (.inr ⟨i,j⟩) x
        let V:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (s,y)))
        actualFillingPair4 ((W.actualWholePhysicalFill oldSide terminal).actualTensor s (.inr ⟨i,j⟩) y) V V<0:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:=B.ch
  letI (i:Ix):ChartedSpace Ω ↥i.val:=B.ch (some i)
  letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  intro G'
  have phys(i:Ix)(kp:0<κ i):C30RTod6TheOneActualPositiveCapHasItsOwnPhysicalSwitchAtEveryParameter N Qe B i (κ i) G trace:=by
    letI:CompactSpace ↥i.val:=compact i
    exact c30rTod6_every_positive_end_in_the_actual_counted_roster_supplies_its_installed_physical_time_minus_drift_on_the_whole_closed_switch_at_all_parameters_from_its_one_original_zero_section_from_the_original_dependent_shoulder_receiver
      R₀ adm N Qe qa qb qψ F i (D i) (e i) (U i) (J₀ i) (l (some i)) (κ i) kp (late0 i)
      B (logs i).1 (logs i).2.symm (zero i) (X₀ i) (phase i) (choice i) G trace (inner i) (lim i)
  have pp:=c30rTod5_one_cofinal_threshold_pays_the_actual_closed_shoulders_of_all_three_positive_gravity_types_in_the_same_installed_filling
    N Qe B G trace κ phys b c bc late C rooms reads L δ dp.le d1
  have ee:=c30rTod5_a_single_cofinal_threshold_pays_all_actual_counted_extreme_closed_shoulders_in_their_same_installed_positive_band
    R₀ compact adm N Qe qa qb qψ F cyc D e old U J₀ l κ B late0 logs zero trace lim X₀ phase choice G unit b c bc late C rooms reads L δ dp.le d1
  let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
  obtain ⟨R₀,headTest⟩:=
    c30rTod5_on_the_same_actual_outer_log_head_every_closed_af_shoulder_pays_the_real_installed_velocity_in_its_own_verified_receiving_angle
      N Qe unitClock qa qb qψ δ dp k eAF r AF rp rad B src written ast.1 ast.2
  let v₀:=max R₀ 1
  have v₀p:0<v₀:=zero_lt_one.trans_le (le_max_right _ _)
  let head:=max (B.base none) (Real.log v₀)+1
  have hb:B.base none<head:=(le_max_left _ _).trans_lt (lt_add_one _)
  have far:R₀<Real.exp head:=calc
    R₀≤v₀:=le_max_left _ _
    _=Real.exp (Real.log v₀):=(Real.exp_log v₀p).symm
    _<Real.exp head:=Real.exp_lt_exp.mpr ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨afOld,afSwitch⟩:=headTest head far
  refine ⟨head,?_,?_⟩
  · intro d hd y
    have dy:(d,y)∈(B.log none).target:=by rw [B.target];exact ⟨hb.trans hd,mem_univ _⟩
    exact afOld ((B.log none).symm (d,y)) ((B.log none).map_target dy)
      (by rw [(B.log none).right_inv dy];exact hd.le)
  filter_upwards [pp,ee] with n poss zeroes
  intro φ p v X A R P W starts prices ratio sides scales tags dom rd af kinds fields model oldSide terminal h h₀ i s ss x xs h₁ h₂ deep
  cases i with
  | none =>
    have closed(j:Idx):IsClosed {q:Q|q∈(B.log j).source ∧ b n j≤(B.log j q).1}:=by
      have H':=C.closedHigh j (b n j) (starts j)
      rw [rooms j,reads j] at H'
      exact H'
    have price(j:Idx)(d:ℝ):let sg:ℝ:=if c30rTod5IsOriginalAFLabel j then 1 else -1
      φ j d=v j*(Real.exp (sg*d)-Real.exp (sg*c n j)):=((prices j).2.2 d).symm.trans (ratio j d)
    have geo:=c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
      B.log (b n) (c n) (bc n) c30rTod5IsOriginalAFLabel φ v (fun k=>(prices k).2.1)
      (fun k=>(prices k).1) price closed X A L R sides (fun k=>(scales k).2.2)
    have pre(t:ℝ):p none t=P.gapUnits none*(Real.exp (c n none)-Real.exp t):=by
      rw [(prices none).2.2 t,geo.2.1 none t,af.2.2.1]
      rfl
    have lo:R.lo none=P.gapUnits none*c30rTod5OriginalRatioScale true (c n none):=by
      rw [(scales none).1,af.2.2.1]
      rfl
    have hi:R.hi none=P.gapUnits none*(2*c30rTod5OriginalRatioScale true (c n none)):=by
      rw [(scales none).2.1,af.2.2.1]
      rfl
    have gram (j:Ang none)(β:Ω):
       let Dθ:Ω→L[ℝ]EuclideanSpace ℝ (Fin 2):=
         mfderiv PC 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ((B.angle none j).symm:Ω→Ang none) β
       let g:=c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) ((B.angle none j).symm β)
       P.γ ⟨none,j⟩ (s,β)=g.bilinearComp Dθ Dθ:=by
      intro Dθ g
      rw [(fields ⟨none,j⟩ (s,β)).2.1]
      change (G.γ none 1 ((B.angle none j).symm β)).bilinearComp Dθ Dθ=g.bilinearComp Dθ Dθ
      rw [(outer _).1]
      rfl
    have drift (j:Ang none)(β:Ω):P.Y ⟨none,j⟩ (s,β)=0 ∧ P.W ⟨none,j⟩ (s,β)=0:=by
      rw [(fields ⟨none,j⟩ (s,β)).2.2.1,(fields ⟨none,j⟩ (s,β)).2.2.2]
      let y:Ang none:=(B.angle none j).symm β
      change (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) PC (B.angle none j) y (G.Yfield none 1 y):Ω)=0 ∧
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) PC (B.angle none j) y (G.Wfield none 1 y):Ω)=0
      simp only [(outer y).2.1,(outer y).2.2,map_zero,and_self]
    exact afSwitch (c n) p φ X L A R W P s ss ss dom rd model
      (P.gapUnits none) (P.gapUnitsPos none) pre lo hi tags af.1 af.2.1 rfl af.2.2.2
      gram drift (sides none) oldSide terminal x xs h₁ h₂ (h₀.trans deep)
  | some i =>
    by_cases hz:κ i=0
    · exact zeroes φ p v X A R P W starts prices ratio sides scales tags dom rd kinds fields model
        oldSide terminal i hz s ss x xs h₁ h₂
    · have hp:0<κ i:=lt_of_le_of_ne (nonneg i) (Ne.symm hz)
      exact poss φ p v X A R P W starts prices ratio sides scales tags dom rd kinds
        (fun j w=>let b:=fields j w;⟨b.1,b.2.1,b.2.2.1⟩) model oldSide terminal i hp s ss x xs h₁ h₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_cofinal_installed_cut_pays_its_real_harmonic_and_all_four_counted_physical_closed_shoulders_after_one_early_head
