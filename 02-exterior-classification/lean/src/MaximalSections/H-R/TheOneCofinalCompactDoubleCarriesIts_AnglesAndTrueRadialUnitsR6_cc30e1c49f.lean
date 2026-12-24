import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales
import C30RTod5TheOriginalHeterogeneousMaterialAngularFieldsGiveTheSameIntrinsicPhysicalCapModelInEveryExactTerminalRoomR2
import C30RTod5TheActualTerminalCoordinatesDecodeTheExactPhysicalOuterAndInnerCapRadiiAndTheirUnroundedDifferentialsR2
import C30RTod5TheActualOriginalParameterMakesTheWholeSamePhysicalDoubleTemporalBeforeAnyMaximalSurfaceR2
import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3
import C30RTod5TheSameActualCausalTubePaysBothGenuineRetainedPhysicalCopiesR5

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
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

/-- Once the angular fields of the actual counted ends are fixed, a
single compact double of the original time has its genuine harmonic,
Rindler, and extreme rounded caps. In the written room the old tensor
is literally unchanged off the actual switch and the cap is the real
physical model with these precise units. No extra choice of a cap
metric or a new chart-compatible model family is made. -/
theorem c30rTod5_the_original_normalized_end_angular_fields_install_their_three_true_physical_caps_on_every_actual_cofinal_double
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L)
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H)
    (time:M→ℝ)(tS:ContMDiffOn STModel RModel ∞ time H.outside)
    (timeRead:∀ p:H.actualOutsideOpen,D.product.symm p=(time p.val,H.actualOrbitProjection p))
    (timeFuture:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
       0<actualStationaryRealTangent (mfderiv STModel RModel time p v))
    (G:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (kind:Idx→C30RTod5OriginalCapType)(κ:Idx→ℝ)
    (outer:∀ i,kind i=.asymptoticallyFlat↔c30rTod5IsOriginalAFLabel i=true)
    (kPos:∀i,kind i=.nondegenerate→0<κ i)
    (positive:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;∀i y,0<G.Γ i 1 y ∧ (∀u w,G.γ i 1 y u w=G.γ i 1 y w u) ∧
      ∀u,u≠0→0<G.γ i 1 y u u)
    (written:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;∀j:Aw,
      let U:Set (ℝ×Ω):=S₁×ˢ(B.angle j.1 j.2).target
      ContDiffOn ℝ ∞ (G.capGamma B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capScreen B.angle j) U ∧
      ContDiffOn ℝ ∞ (G.capY B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capW B.angle j) U)
    (old:Bool×Q)(terminal:Aw):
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
          c30rGSharpFromOriginal D Q₀ p₀ 1 (actualAxisRepack.symm (s,(extChartAt CutModel p₀) q.val)) :=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:=B.ch
  intro e θ b c K n
  obtain ⟨φ,p,v,X,A,R,depth,rat,rg,scale,label,side,deep,native,enter,dom,cod,read₀⟩:=domains.1 n
  let outerLabel:=c30rTod5IsOriginalAFLabel (I:=I)
  let Gp(i:Idx):ℝ:=(c30rTod5PhysicalDepthGap (outerLabel i) (c n i) (b n i))⁻¹
  let ep(i:Idx):ℝ:=c30rTod5OriginalRatioScale (outerLabel i) (c n i)
  have lc(i:Idx):b n i+1+Real.log 8<c n i:=lt_add_one _
  have geo:=c30rTod5_the_native_gap_exactly_reads_the_true_cap_radius_and_its_signed_unrounded_radial_differential
    e outerLabel (b n) (c n) lc φ p v
    (fun i=>⟨(rg i).2.1,(rg i).2.2.1,(rg i).2.2.2.1,(rg i).2.2.2.2.1,(rg i).2.2.2.2.2⟩)
    (fun i x=>(rat i).2.2 x) X
  have epPos(i:Idx):0<ep i:=(geo.1 i).2.1
  have gPos(i:Idx):0<Gp i:=(geo.1 i).1
  have tar (j:Aw):Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=by
    rintro _ ⟨z,Z,rfl⟩
    rw [cod j] at Z
    change ((z.1.val∈(p j.1).target ∧ z.2∈(θ j.1 j.2).target) ∧
      ((p j.1).symm z.1.val,(θ j.1 j.2).symm z.2)∈(e j.1).target) at Z
    exact Z.1.2
  have oldOuter(j:Aw)(k:kind (R.label j)=.asymptoticallyFlat)(q:K n)(qS:q∈(A.terminal j).source):
      0<3*ep (R.label j)-X.radius q.val/Gp (R.label j):=by
    have q' := qS
    rw [dom j] at q'
    change q.val∈(e j.1).source ∧ (e j.1 q.val)∈((p j.1).prod (θ j.1 j.2)).source at q'
    have past:(e j.1 q.val).1∈(p j.1).source:=q'.2.1
    rw [(rat j.1).2.1] at past
    have eq:R.label j=j.1:=congrFun label j
    have af:outerLabel j.1=true:=(outer j.1).1 (eq ▸ k)
    have E:0<(if outerLabel j.1 then 3*ep j.1-X.radius q.val/Gp j.1 else
        ep j.1/4+X.radius q.val/Gp j.1):=(geo.2 j.1 q q'.1 past).2.2.2.1
    rw [eq]
    simpa only [af,↓reduceIte] using E
  let tUnits(i:Idx):ℝ := if outerLabel i then D.a else 1
  have tPos(i:Idx):0<tUnits i:=by
    change 0<(if outerLabel i then D.a else 1)
    split <;> first | exact D.a0 | exact zero_lt_one
  let P:=G.to_actual_original_angular_cap_seed (R:=R) (S₀:=S₁) θ e p label dom cod read₀
    B.angleSmooth B.angleInvSmooth kind ep Gp tUnits κ epPos gPos tPos kPos
    (fun s h=>by rw [mem_singleton_iff.mp h]; exact zero_lt_one)
    (fun i s h y=>by rw [mem_singleton_iff.mp h]; exact positive i y)
    (fun j=>let h:=written j;let U:=Set.prod_mono (Subset.rfl : S₁⊆S₁) (tar j)
      ⟨h.1.mono U,h.2.1.mono U,h.2.2.1.mono U,h.2.2.2.mono U⟩)
    oldOuter
  have timeZero(s:ℝ)(q:Q):time (D.product (s,q)).val=s:=
    (congrArg Prod.fst (timeRead (D.product (s,q)))).symm.trans (congrArg Prod.fst (D.product.symm_apply_apply _))
  have band:S₁⊆Icc (0:ℝ) 1:=fun s h=>by rw [mem_singleton_iff.mp h]; exact ⟨zero_le_one,le_rfl⟩
  let W:=P.producesIntrinsicCaps.toOriginalEndModelBook D Q₀ native enter time tS timeZero
    (fun q v=>timeFuture q.val q.property v) (mem_singleton 1) band
    (fun s h=>Or.inl (mem_singleton_iff.mp h)) (fun _ _ _ _ _ s h=>Or.inl (mem_singleton_iff.mp h))
  refine ⟨φ,p,v,X,A,R,P,W,depth,rat,rg,scale,label,side,dom,cod,read₀,(fun _=>⟨rfl,rfl,rfl,rfl,rfl⟩),(fun _ _=>⟨rfl,rfl,rfl,rfl⟩),(fun _=>rfl),?_⟩
  intro Δ Z
  refine ⟨(fun i x h=>W.actualOriginalClockIsTemporalOnTheWholePhysicalDouble old terminal i x h),?_,?_⟩
  · intro j x h
    let R':=(W.physicalRoomBook old terminal).physicalFilling
    exact R'.actual_physical_filling_reads_its_written_home 1 W.one (.cap j) x h
  · intro q u b₀ p₀ h
    obtain ⟨xs,xr,law⟩:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b₀ p₀ q u h
    exact ⟨xs,xr,(fun s=>law 1 W.one s)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_normalized_end_angular_fields_install_their_three_true_physical_caps_on_every_actual_cofinal_double
