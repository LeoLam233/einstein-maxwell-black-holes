import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6
import C30RTod5TheActualCofinalFillingDomainsRetainTheExactNativeInnerAngleStructuresAndBothDirectionsOfTheirTrueRoundOuterSphere
import C30RTod5OneTrueRoundOuterScreenAndTheExactlyRecordedInnerFieldsWriteTheirOwnHeterogeneousPhysicalCapGeometryR6
import C30RTod5TheTwoActualMixedPhysicalClockPacketsContinueTheirOriginalAngularScreenAndStationaryDriftIntoTheSameTrueRindlerCapWithoutAnyNewChoiceOfZeroRimR3
import C30RTod5TheBareOriginalExteriorOwnsItsActualGlobalTemporalProductAndBothFieldsInTheVerySameFourPhysicalRimPacketsR8
namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} [Finite I] {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ i:Idx,Ang i)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)


/-- The mathematical output at every true physical cutoff: exact
unrounded signed units, literal old unchanged spacetime rooms and the
three models in their real outer/inner angular charts on one double. -/
def C30RTod5NativeCofinalPhysicalCapsAreInstalled
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H)
    (G:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (kind:Idx→C30RTod5OriginalCapType)(κ:Idx→ℝ)
    (old:Bool×Q)(terminal:Aw):Prop :=
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:=B.ch
    let e:=B.log
    let θ:=B.angle
    let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut e (c n)
    ∀n,∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
      (P:C30RTod5OriginalAngularCapSeed R S₁)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S₁),
      (∀i,C.start i≤b n i ∧ m i<b n i ∧ B.base i<b n i) ∧
      (∀i,v i≠0 ∧ (p i).source=Ioi (b n i) ∧
        ∀x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
          p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i))) ∧
      (∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c n i)=0 ∧ φ i (b n i)=1 ∧
        (p i).source=Ioi (b n i) ∧ ∀x,p i x=φ i x) ∧
      (∀i,
        let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
        let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
        R.lo i=g*(if c30rTod5IsOriginalAFLabel i then eps else eps/4) ∧
        R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*eps else 3*eps/4) ∧
        R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps)) ∧
      R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (e i).source) ∧
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) ∧
      (∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart e p θ j).target) ∧
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) ∧
      (∀i,P.kind i=kind i ∧ P.κ i=κ i ∧
        P.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i) ∧
        P.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹ ∧ P.timeUnits i=(if c30rTod5IsOriginalAFLabel i then D.a else 1)) ∧
      (∀j z,P.Γ j z=G.capGamma θ j z ∧ P.γ j z=G.capScreen θ j z ∧ P.Y j z=G.capY θ j z ∧ P.W j z=G.capW θ j z) ∧
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j) ∧
      let Δ:=A.closedWrittenDoubleCover.repackNative L
      let Z:=W.actualWholePhysicalFill old terminal
      (∀i x,x∈(Δ.chart i).source→((Z.actualTensor 1 i (Δ.chart i x))⁻¹) 0 0<0) ∧
      (∀j x,x∈R.physicalRoom (.cap j)→Z.actualTensor 1 (.inr j) (Δ.chart (.inr j) x)=
        P.producesIntrinsicCaps.writtenModel j 1 (Δ.chart (.inr j) x)) ∧
      ∀ (q:K n),q∉R.baseClosed→∀ b₀ p₀,q.val∈(extChartAt CutModel p₀).source→
        let x:=actualFillingDoubleIncl (X.radius∘(Subtype.val:K n→Q)) b₀ q
        let i:C30RTod5SignedFillIndex H Aw:=.inl (b₀,p₀)
        x∈(Δ.chart i).source ∧ Δ.chart i x=(extChartAt CutModel p₀) q.val ∧
        ∀s:ℝ,Z.actualTensor 1 i (Δ.chart i x)=
          c30rGSharpFromOriginal D Q₀ p₀ 1 (actualAxisRepack.symm (s,(extChartAt CutModel p₀) q.val))

/-- From the physical clock matching and the very same terminal
zero cuts, the one selected outer model and every true inner phase
supply one original cofinal family. Complex Ernst fields are not
chosen on a different spacetime; at this stage the level-one metric
on the retained original rooms is literally the original geometry. -/
theorem c30rTod5_the_original_matched_temporal_product_and_its_same_physical_cap_sources_supply_every_true_cofinal_model_filling
    [∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {old:ActualGraphNativeLogClockCollars Q Idx}
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (J₀:∀i:I,ℝ→Y i→M)
    (zeros:C30RTod5ExactWrittenClockZeroEvents adm U J₀)
    (matchClock:C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀)
    (recipe:∀i,C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock (U i) (J₀ i))
    (Q₀:ActualNormalizedErnstPotentials H)(p₀:Bool×Q)(j₀:Aw):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
      (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel),
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF r ∧
      (B.log none).source=eAF.source ∧
      (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
      letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃ (A:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (A i))
        (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
        (kind:Idx→C30RTod5OriginalCapType)(κ:Idx→ℝ),
        (∀ i:I,∀s y,G.Γ (some i) s y=(A i).Γ y∧G.γ (some i) s y=(A i).γ y ∧
          G.Yfield (some i) s y=(A i).Y y∧G.Wfield (some i) s y=(A i).W y) ∧
        (kind none=.asymptoticallyFlat) ∧
        C30RTod5NativeCofinalPhysicalCapsAreInstalled C B a L N Q₀ G kind κ p₀ j₀:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨C,eAF,k,r,N,T,rp,tar,oroom,odepth,os,oi,oread,native,inner,tS,future,tRead,
    sameA,sameM,sameE,sameB,sameT,sameInv,a,late,afgerm,itgerm,tzero⟩:=matchClock
  have zz(i:I)(s:ℝ)(h:a (some i)<s)(y:Y i):
      (N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y:=by
    have L:(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
    obtain ⟨Y,ye,Y0⟩:=zeros i s (L.trans_lt h) y
    let p:H.actualOutsideOpen:=⟨J₀ i s y,Y⟩
    have r:N.product.symm p=(0,(U i).chart.symm (s,y)):=(tRead p).trans (Prod.ext (tzero i s h y) ye.symm)
    have eq:N.product (0,(U i).chart.symm (s,y))=p:=
      (congrArg N.product r).symm.trans (N.product.apply_symm_apply p)
    exact congrArg (fun z:H.actualOutsideOpen=>z.val) eq
  obtain ⟨B,L,src,outerRead,logs,chIn,outerSmooth,domains⟩:=
    c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions
      adm old U C eAF r a tar oroom odepth ⟨os,oi⟩ inner
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  let Phase(i:I)(j:ChartedSpace Ω (Y i)):Prop:=
    letI:ChartedSpace Ω (Y i):=j
    ∃ A:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i),Nonempty (C30RTod5ActualCommonCapAngularPhase A)
  have caps(i:I):∃κ:ℝ,0≤κ ∧ Phase i (B.ch (some i)):=by
    obtain ⟨κ,pos,read⟩:=recipe i
    refine ⟨κ,pos,(congrArg (Phase i) (chIn i)).mpr ?_⟩
    have l:(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
    exact read N (a (some i)) l (zz i)
  choose κᵢ kPos capWitness using caps
  have capEach(i:I):∃A:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i),Nonempty (C30RTod5ActualCommonCapAngularPhase A):=
    capWitness i
  choose A phase using capEach
  obtain ⟨G,out,inp,good,write⟩:=
    c30rTod5_the_same_registered_typed_angular_fields_pay_all_original_cap_overlap_inputs_in_their_existing_heterogeneous_rooms
      B outerSmooth A
  let κ:Idx→ℝ:=fun j=>j.elim 0 κᵢ
  let kind:Idx→C30RTod5OriginalCapType:=fun j=>j.elim .asymptoticallyFlat
    (fun i=>if κᵢ i=0 then .degenerate else .nondegenerate)
  have readKind(j:Idx):kind j=.asymptoticallyFlat↔c30rTod5IsOriginalAFLabel j=true:=by
    cases j with
    | none=>simp [kind,c30rTod5IsOriginalAFLabel]
    | some i=>
      by_cases H₁:κᵢ i=0 <;> simp [kind,H₁,c30rTod5IsOriginalAFLabel]
  have kpos(j:Idx):kind j=.nondegenerate→0<κ j:=by
    cases j with
    | none=>intro h;cases h
    | some i=>
      intro h
      have no:κᵢ i≠0:=by
        intro b
        simp [kind,b] at h
      exact lt_of_le_of_ne (kPos i) no.symm
  refine ⟨C,N,T,eAF,k,r,B,a,L,tS,tRead,native,src,outerRead,(fun i=>⟨logs i,chIn i⟩),zz,domains,
    A,(fun i=>(phase i).some),G,kind,κ,inp,rfl,?_⟩
  exact c30rTod5_the_original_normalized_end_angular_fields_install_their_three_true_physical_caps_on_every_actual_cofinal_double
    C B a L domains N Q₀ T tS tRead future G kind κ readKind kpos good write p₀ j₀
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_matched_temporal_product_and_its_same_physical_cap_sources_supply_every_true_cofinal_model_filling
