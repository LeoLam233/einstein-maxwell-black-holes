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

set_option maxHeartbeats 0 in
/-- Install the exact three original caps on the same radial book,
with one fixed physical double for every member of the closed positive
parameter band. Only the actual end-buffer clock is used away from the
old parameter; the original core metric is kept literally, without
assuming that the old global slices remain temporal there. -/
theorem c30rTod5_the_same_actual_end_fields_and_true_annular_temporality_install_one_physical_filling_for_the_entire_positive_parameter_band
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
    (δ:ℝ)(δp:0<δ)(δ₁:δ≤1)
    (kind:Idx→C30RTod5OriginalCapType)(κ:Idx→ℝ)
    (outer:∀ i,kind i=.asymptoticallyFlat↔c30rTod5IsOriginalAFLabel i=true)
    (kPos:∀i,kind i=.nondegenerate→0<κ i)
    (positive:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;∀i,∀s∈Icc δ 1,∀y,0<G.Γ i s y ∧ (∀u w,G.γ i s y u w=G.γ i s y w u) ∧
      ∀u,u≠0→0<G.γ i s y u u)
    (written:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;∀j:Aw,
      let U:Set (ℝ×Ω):=(Icc δ (1:ℝ))×ˢ(B.angle j.1 j.2).target
      ContDiffOn ℝ ∞ (G.capGamma B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capScreen B.angle j) U ∧
      ContDiffOn ℝ ∞ (G.capY B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capW B.angle j) U)
    (gap:∀q:Q,c30rOriginalF H (D.product (0,q)).val<1)
    (tails:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;∀i (q:Q),q∈(B.log i).source→m i≤(B.log i q).1→∀s∈Icc δ 1,
       let f:=c30rOriginalF H (D.product (0,q)).val
       let b:=c30rTod5OriginalTrueOrbitInverseClock D q
       (∃lam:ℝ,c30rSourceLambda s≤lam ∧ lam<1 ∧ 1-(1-lam)^2/4≤f ∧ b≤ -1+(1-lam)^2/4) ∨
       (∃C:ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)))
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
      (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R (Icc δ (1:ℝ))),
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
      (∀i x,x∈(Δ.chart i).source→∀s∈Icc δ 1,x∈R.actualTemporalEndZone →
        ((Z.actualTensor s i (Δ.chart i x))⁻¹) 0 0<0) ∧
      (∀j x,x∈R.physicalRoom (.cap j)→∀s∈Icc δ 1,Z.actualTensor s (.inr j) (Δ.chart (.inr j) x)=
        P.producesIntrinsicCaps.writtenModel j s (Δ.chart (.inr j) x)) ∧
      ∀ (q:K n),q∉R.baseClosed→∀ b₀ p₀,q.val∈(extChartAt CutModel p₀).source→
        let x:=actualFillingDoubleIncl (X.radius∘(Subtype.val:K n→Q)) b₀ q
        let i:C30RTod5SignedFillIndex H Aw:=.inl (b₀,p₀)
        x∈(Δ.chart i).source ∧ Δ.chart i x=(extChartAt CutModel p₀) q.val ∧
        ∀s∈Icc δ 1,∀t:ℝ,Z.actualTensor s i (Δ.chart i x)=
          c30rGSharpFromOriginal D Q₀ p₀ s (actualAxisRepack.symm (t,(extChartAt CutModel p₀) q.val)) :=by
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
  let P:=G.to_actual_original_angular_cap_seed (R:=R) (S₀:=(Icc δ (1:ℝ))) θ e p label dom cod read₀
    B.angleSmooth B.angleInvSmooth kind ep Gp tUnits κ epPos gPos tPos kPos
    (fun s h=>δp.trans_le h.1)
    positive
    (fun j=>let h:=written j;let U:=Set.prod_mono (Subset.rfl : (Icc δ (1:ℝ))⊆(Icc δ (1:ℝ))) (tar j)
      ⟨h.1.mono U,h.2.1.mono U,h.2.2.1.mono U,h.2.2.2.mono U⟩)
    oldOuter
  have timeZero(s:ℝ)(q:Q):time (D.product (s,q)).val=s:=
    (congrArg Prod.fst (timeRead (D.product (s,q)))).symm.trans (congrArg Prod.fst (D.product.symm_apply_apply _))
  have band:Icc δ (1:ℝ)⊆Icc (0:ℝ) 1:=fun s h=>⟨δp.le.trans h.1,h.2⟩
  have inside (i:Idx)(q:K n)(inSide:q∈R.side i)(small:X.radius q.val<R.hiOpen i):
      q.val∈(e i).source ∧ m i≤(e i q.val).1:=by
    have qi:q.val∈(e i).source := by
      rw [side i] at inSide
      exact inSide
    have openLt:(R.hiOpen i)<1:=by
      rw [(scale i).2.2]
      exact (geo.1 i).2.2.2
    have dLt:=small.trans openLt
    have dp:b n i<(e i q.val).1:=by
      by_contra! h
      have vge:1≤φ i ((e i q.val).1):= ((rg i).2.2.2.1).symm.le.trans ((rg i).2.1.antitone h)
      rw [X.exactClippedRadius i q.val qi,max_eq_right (zero_le_one.trans vge),min_eq_left vge] at dLt
      exact (lt_irrefl (1:ℝ)) dLt
    exact ⟨qi,(depth i).2.1.le.trans dp.le⟩
  let W:=P.producesIntrinsicCaps.toOriginalEndModelBook D Q₀ native enter time tS timeZero
    (fun q v=>timeFuture q.val q.property v) ⟨δ₁,le_rfl⟩ band
    (fun _ _=>Or.inr (fun q=>gap q.val))
    (fun i q si _ small s hs=>let h:=inside i q si small;Or.inr (tails i q.val h.1 h.2 s hs))
  refine ⟨φ,p,v,X,A,R,P,W,depth,rat,rg,scale,label,side,dom,cod,read₀,(fun _=>⟨rfl,rfl,rfl,rfl,rfl⟩),(fun _ _=>⟨rfl,rfl,rfl,rfl⟩),(fun _=>rfl),?_⟩
  intro Δ Z
  refine ⟨(fun i x h s hs J=>W.actualClockInTheWholeRealTemporalBuffer old terminal s hs i x h J),?_,?_⟩
  · intro j x h s hs
    let R':=(W.physicalRoomBook old terminal).physicalFilling
    exact R'.actual_physical_filling_reads_its_written_home s hs (.cap j) x h
  · intro q u b₀ p₀ h
    obtain ⟨xs,xr,law⟩:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b₀ p₀ q u h
    exact ⟨xs,xr,law⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_end_fields_and_true_annular_temporality_install_one_physical_filling_for_the_entire_positive_parameter_band
