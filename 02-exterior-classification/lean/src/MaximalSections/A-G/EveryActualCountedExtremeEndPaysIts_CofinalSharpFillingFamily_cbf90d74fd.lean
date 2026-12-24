import C30RTod5TheOriginalCountedExtremeMemberSuppliesItsInstalledClosedShoulderWithoutChoosingAnotherPhysicalWriterR2
import C30RTod5TheSameOriginalCofinalCutPaysAllItsPositiveGravityShouldersFromTheRegisteredAngularCapFamilyR3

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
local instance c30rTod5RegisteredCofinalExtremeOrbitChart {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod5ActualCofinalExtremeAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod5ActualCofinalExtremeAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle EndY))
set_option maxHeartbeats 0 in
theorem c30rTod5_a_single_cofinal_threshold_pays_all_actual_counted_extreme_closed_shoulders_in_their_same_installed_positive_band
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
    (b c:ℕ→Idx→ℝ)(bc:∀n i,b n i+1+Real.log 8<c n i)
    (late:∀i:Ix,Tendsto (fun n=>c n (some i)) atTop atTop)
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (rooms:∀i,(C.room i:Set Q)=(B.log i).source)(reads:∀i,C.depth i=fun q=>(B.log i q).1)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(δ:ℝ)(d0:0≤δ)(d1:δ≤1):
    letI:=B.ch
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) trace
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
      (∀i:Ix,P.kind (some i)= (if κ i=0 then .degenerate else .nondegenerate) ∧
        P.κ (some i)=κ i ∧ P.scale (some i)=c30rTod5OriginalRatioScale false (c n (some i)) ∧
        P.gapUnits (some i)=(c30rTod5PhysicalDepthGap false (c n (some i)) (b n (some i)))⁻¹ ∧
        P.timeUnits (some i)=1)→
      (∀j z,P.Γ j z=G'.capGamma B.angle j z ∧ P.γ j z=G'.capScreen B.angle j z ∧ P.Y j z=G'.capY B.angle j z ∧ P.W j z=G'.capW B.angle j z)→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      ∀ oldSide terminal i,κ i=0→C30RTod5OneActualClosedShoulderPaysItsPhase N Qe (B:=B) P W oldSide terminal (some i):=by
  classical
  letI:=B.ch
  intro G'
  letI (i:Ix):ChartedSpace Ω ↥i.val:=B.ch (some i)
  let phys(i:Ix)(h:κ i=0):=by
    letI:CompactSpace ↥i.val:=compact i
    exact c30rTod5_each_extreme_member_of_the_same_counted_physical_roster_pays_its_actual_closed_shoulder_on_the_original_parameter_family
      R₀ adm N Qe qa qb qψ F i (cyc i) (D i) (e i) (U i) (J₀ i) (l (some i)) (κ i) h (late0 i)
      B (logs i).1 (logs i).2.symm (zero i) (X₀ i) (phase i) (choice i) G trace (unit i) (lim i)
  have common:∀ᶠ n in atTop,∀ i:Ix,∀ h:κ i=0,
      c30rTod5OriginalRatioScale false (c n (some i))<(phys i h).choose:=by
    have each(i:{i:Ix//κ i=0}):∀ᶠ n in atTop,
        c30rTod5OriginalRatioScale false (c n (some i.val))<(phys i.val i.property).choose:=by
      have wp:0<(phys i.val i.property).choose:=(phys i.val i.property).choose_spec.1
      have t:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (late i.val))
      have z:Tendsto (fun n=>c30rTod5OriginalRatioScale false (c n (some i.val))) atTop (𝓝 0):=by
        simpa [c30rTod5OriginalRatioScale,c30rTod5PhysicalDepthRadius] using t.const_mul (4:ℝ)
      exact z.eventually (gt_mem_nhds wp)
    exact (Filter.eventually_all.mpr each).mono (fun _ h i p=>h ⟨i,p⟩)
  filter_upwards [common] with n nw
  intro φ p v X A R P W starts prices ratio sides scale label dom read kind fields installed oldSide terminal i hi
  have closed(k:Idx):IsClosed {q:Q|q∈(B.log k).source ∧ b n k≤(B.log k q).1}:=by
    have h:=C.closedHigh k (b n k) (starts k)
    rw [rooms k,reads k] at h
    exact h
  have price(k:Idx)(d:ℝ):let σ:ℝ:=if c30rTod5IsOriginalAFLabel k then 1 else -1
      φ k d=v k*(Real.exp (σ*d)-Real.exp (σ*c n k)):=((prices k).2.2 d).symm.trans (ratio k d)
  have geo:=c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
    B.log (b n) (c n) (bc n) c30rTod5IsOriginalAFLabel φ v (fun k=>(prices k).2.1)
    (fun k=>(prices k).1) price closed X A L R sides (fun k=>(scale k).2.2)
  obtain ⟨ki,kap,sc,gp,tm⟩:=kind i
  have ki':P.kind (some i)=.degenerate:=by simpa only [hi,if_true] using ki
  have row(t:ℝ):p (some i) t=P.gapUnits (some i)*(Real.exp (-t)-Real.exp (-(c n (some i)))):=by
    rw [(prices (some i)).2.2 t,geo.2.1 (some i) t,gp]
    rfl
  have afSome:c30rTod5IsOriginalAFLabel (some i)=false:=rfl
  have low:R.lo (some i)=P.gapUnits (some i)*P.scale (some i)/4:=by
    rw [(scale (some i)).1,gp,sc,afSome]; simp only [Bool.false_eq_true,ite_false];ring
  have high:R.hi (some i)=3*P.gapUnits (some i)*P.scale (some i)/4:=by
    rw [(scale (some i)).2.1,gp,sc,afSome]; simp only [Bool.false_eq_true,ite_false];ring

  have bandIn:Icc δ (1:ℝ)⊆Icc 0 1:=fun _ p=>⟨d0.trans p.1,p.2⟩
  exact (phys i hi).choose_spec.2 (c n) p φ X L A R P W ⟨d1,le_rfl⟩ bandIn
    (P.gapUnits (some i)) (P.gapUnitsPos (some i)) (nw i hi) dom read label row installed ki' rfl tm sc
    (by rw [←sc];exact low) (by rw [←sc];exact high) fields oldSide terminal

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_single_cofinal_threshold_pays_all_actual_counted_extreme_closed_shoulders_in_their_same_installed_positive_band
