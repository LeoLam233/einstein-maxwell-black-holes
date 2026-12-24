import C30RTod5TheSameActualSharpDoublePreservesTheSingleFixedOriginalCoreTravelTimeSeparatelyFromItsEntireLateFillingPathBook
import C30RTod5TheOriginalUnroundedPhaseAndItsActualReceivingClosedShouldersPayEveryTrueLongBandBeforeItsMaximalSolveR4
import C30RTod5TheActualCofinalRadiusMakesItsRealObserverBuffersClosedAndKeepsTheEntireEarlierCausalFootprintUnroundedR2
import C30RTod5TheSameAlreadySelectedCausalFillingFindsItsGenuineOuterObserverAnchorOnItsOwnHarmonicSeamR2

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I][Fintype (Option I)]{Y:I→Type u}
  [∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ i:Idx,Ang i)
local instance : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
/-- The same physically filled sharp double has the complete
two-way timelike paths for its whole positive parameter band and
an actual normalized maximal solution at the old endpoint. Every
end covector is paid from the original matched logarithmic clock
and the installed true shell; there is no new temporal assumption
on the whole doubled geometry. -/
theorem c30rTod5_one_actual_path_ready_sharp_filling_saves_the_fixed_original_core_arrival_clock_with_its_own_seed_and_outer_anchor
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (rooms:∀i,(Book.room i:Set Q)=(B.log i).source)
    (depth:∀i,Book.depth i=fun q=>(B.log i q).1)
    (δ:ℝ)(δ0:0≤δ)(m:Idx→ℝ)
    (clock:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c h:Idx→ℝ)
    (rh:∀i,B.base i<h i)(mh:∀i,m i≤h i)(hb:∀i,h i≤b i)(bc:∀i,b i+1+Real.log 8<c i)
    (starts:∀i,Book.start i≤b i)
    (apart:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
    (price:∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
      (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x)
    (ratio:∀i x,let sg:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
        p i x=v i*(Real.exp (sg*x)-Real.exp (sg*c i)))
    (X:C30RTod5SamePhysicalCutRadius B.log c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:(c30rTod5SameOriginalCut B.log c)→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (sides:∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)
    (scales:∀i,
      let g:=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹
      let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)
      R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps))
    (src:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (cod:∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).target)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (Pcap:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
    (install:∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)
    (label:R.label=Sigma.fst)
    (outer:Pcap.kind none=.asymptoticallyFlat)
    (gaps:∀i,Pcap.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹)
    (eps:∀i,Pcap.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i))
    (hi:∀i,R.hi i=Pcap.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 2*Pcap.scale i else 3*Pcap.scale i/4))
    (old:Bool×Q)(terminal:Aw)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (z:SpaceModel)(zD:H.selectedEnd.ι z∈H.outside)
    (core:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore N (c30rTod5SameOriginalCut B.log h)))
    (O:Set Q)(OO:IsOpen O)(OK:O⊆(c30rTod5SameOriginalCut B.log c))(UO:c30rTod5SameOriginalCut B.log h⊆O)
    (before:∀q∈O,∀i,q∈(B.log i).source→(B.log i q).1<b i)
    (tube:∀x (xx:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior xx⟩∈O)
    (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let x:=(N.product (0,q)).val;H.g x (H.T x) (H.T x)<0)
    (outerSrc:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈(B.log none).source)
    (head:(B.log none (H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩)).1=h none)
    (P:∀i:Idx,StationaryFlow (Ang i))(amp wind:Idx→ℝ)
    (fix:∀t y,(P none).eval t y=y)
    (angMan:letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))
    (angNE:∀i:Idx,Nonempty (Ang i))(angC:∀i:Idx,CompactSpace (Ang i))
    (fs:letI:=B.ch;∀ i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞ (fun w:ℝ×Ang i=>(P i).eval w.1 w.2)):
    letI:=B.ch
    let K:=c30rTod5SameOriginalCut B.log c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let p₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
    let T₀:=|W.time (H.flow.eval core.a (H.selectedEnd.ι z))|+|W.time (H.flow.eval core.b (H.selectedEnd.ι z))|

    (∀i j s,s∈Icc δ (1:ℝ)→∀y,y∈(B.angle i j).source→
      let Dθ:=mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) (B.angle i j) y
      let v:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(P i).eval t y) 0 (1:ℝ)
      Pcap.Y ⟨i,j⟩ (s,B.angle i j y)=amp i • Dθ v ∧
      Pcap.W ⟨i,j⟩ (s,B.angle i j y)=wind i • Dθ v) →
    (∀i x,h i≤x→∀y:Ang i,
      let α:=Pcap.timeUnits i*(match Pcap.kind i with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>amp i
        | .degenerate=>amp i+Real.exp (-x)*wind i)
      let C₀:ℝ→M:=fun t=>(N.product (t,(B.log i).symm (x,(P i).eval (-α*t) y))).val
      H.g (C₀ 0) (velocity C₀ 0) (velocity C₀ 0)<0) →
    (∀s∈Icc δ (1:ℝ),∀ (i:Idx)(x:D),x.val.2∈R.side i→R.lo i≤d x.val.2→d x.val.2≤R.hi i→
      h i≤(B.log i x.val.2.val).1→
      ∃j:Ang i,(B.log i x.val.2.val).2∈(B.angle i j).source ∧
        let y:=C.chart (.inr ⟨i,j⟩) x
        let V:=actualAxisRepack.symm (1,L (0,-Pcap.producesIntrinsicCaps.drift ⟨i,j⟩ (s,y)))
        actualFillingPair4 (Z.actualTensor s (.inr ⟨i,j⟩) y) V V<0) →
    ∃ (j:D→C30RTod5SignedFillIndex H Aw)(J:∀x,x∈(C.chart (j x)).source),
      let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
      ∃ (F:C30RTod5ActualSameFillingSharpFamily A')
        (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val)
        (D':ActualFillingNativeADMAtlas A')(u:D→ᵇℝ)(T:ℝ),
        (∀x,A'.chart x=C.chart (j x)) ∧
        (∀ (q:K) (s:Bool),0<d q→j (actualFillingDoubleIncl d s q)=.inl (s,q.val)) ∧
        (∀s∈Icc δ (1:ℝ),∀ x y,F.G s x y=Z.actualTensor s (j x) y) ∧
        (∀x a b,ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>F.G z.1 x z.2 a b) (Icc δ 1×ˢ(A'.chart x).target)) ∧
        (∀s∈Icc δ (1:ℝ),∀x y,y∈(A'.chart x).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀a b,actualFillingPair4 (F.G s x y) a b=graphMinkowskiPair (J a) (J b)) ∧
        (∀s:Icc δ (1:ℝ),∀x y,(U s).v x y=
          (1-R.observerJoinCoefficient ((A'.chart x).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 x y)+
            R.observerJoinCoefficient ((A'.chart x).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val x y)) ∧
        (∀x y,y∈(A'.chart x).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v x y)) ∧
        C30RTod5ActualNormalizedSharpZero F p₀ 1 u ∧
        (∀μ∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ μ) ∧

        (∀s:Icc δ (1:ℝ),∀x,
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T,p₀) (0,x) ∧
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T,p₀)) ∧
        (∀b:Bool,∀s:Icc δ (1:ℝ),∀q:K,q.val∈c30rTod5SameOriginalCut B.log h→
          let p₁:=actualFillingDoubleIncl d b ⟨q₀,OK zO⟩
          let x:=actualFillingDoubleIncl d b q
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T₀,p₁) (0,x) ∧
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T₀,p₁)) ∧
        ∃p:D,∀s:Icc δ (1:ℝ),
          let y:=A'.chart p p
          let M:=F.G s.val p y
          (U s).v p y=c30rTod5ActualUnitTimeSpatialColumn M ∧ (M⁻¹) 0 0<0 ∧ M 0 0<0:=by
  classical
  letI:=B.ch
  intro K d D C cs Z q₀ p₀ T₀ field original switched
  letI:ChartedSpace SpaceModel D:=cs
  have closed(i:Idx):IsClosed {q:Q|q∈(B.log i).source ∧ b i≤(B.log i q).1}:=by
    have h:=Book.closedHigh i (b i) (starts i)
    rw [rooms i,depth i] at h
    exact h
  have row(i:Idx)(x:ℝ):let sg:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
      φ i x=v i*(Real.exp (sg*x)-Real.exp (sg*c i)):=
    ((price i).2.2.2.2.2 x).symm.trans (ratio i x)
  obtain ⟨small,exactRadius,buffer,retained⟩:=
    c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
      B.log b c bc c30rTod5IsOriginalAFLabel φ v (fun i=>(price i).2.2.2.1)
      (fun i=>(price i).2.1) row closed X A L R sides scales
  have keep(q:Q)(h:q∈O):(⟨q,OK h⟩:K)∉R.baseClosed:=retained _ (before q h)
  have gapRead(i:Idx)(ki:Pcap.kind i=.degenerate):
      R.hi i=Pcap.gapUnits i*(3*Pcap.scale i/4) ∧ Pcap.scale i=4*Real.exp (-(c i)) ∧
      ∀s,φ i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-(c i))):=by
    have no:c30rTod5IsOriginalAFLabel i=false:=by
      cases i with
      | none=>rw [outer] at ki;cases ki
      | some i=>rfl
    refine ⟨by simpa only [no,Bool.false_eq_true,if_false] using hi i,
      by rw [eps i,no];rfl,?_⟩
    intro s
    rw [exactRadius i s,←gaps i,no]
    rfl
  have later(i:Idx):h i<c i:=by
    have l:0≤Real.log (8:ℝ):=Real.log_nonneg (by norm_num)
    linarith only [l,bc i,hb i]
  have capRead(j:Aw)(x:D)(xh:x∈R.physicalRoom (.cap j))(s:ℝ)(ss:s∈Icc δ (1:ℝ)):
      Z.actualTensor s (.inr j) (C.chart (.inr j) x)=Pcap.producesIntrinsicCaps.writtenModel j s (C.chart (.inr j) x):=by
    have q:=(W.physicalRoomBook old terminal).physicalFilling.actual_physical_filling_reads_its_written_home s ss (.cap j) x xh
    change Z.actualTensor s (.inr j) (C.chart (.inr j) x)=W.model j s (C.chart (.inr j) x) at q
    rw [install j] at q
    exact q
  obtain ⟨j,J,F,U,D',u,T,cj,oldRead,same,joint,lor,Uread,Ucontinuous,seed,branch,path,corePaths⟩:=
    c30rTod5_the_original_causal_core_keeps_its_same_fixed_travel_clock_inside_every_actual_late_sharp_path_book_and_maximal_seed
      N Qe B δ δ0 m clock L b c h rh mh hb bc apart φ p v price ratio X A R sides scales src cod read
      W old terminal gap buffer z zD core O OO OK UO keep tube zO calm outerSrc head P fix angMan angNE angC fs
      (c30rTod5_the_same_actual_long_bands_pay_all4_native_velocity_signs_from_the_real_unrounded_original_phase_and_their_own_genuine_receiving_shoulders
        N Qe B L b c h rh later φ p
        (fun i=>⟨(price i).2.1,(price i).2.2.2.1,(price i).2.2.2.2.1⟩)
        A R label sides (fun i=>(R.hiLtOpen i).trans (small i)) src read W Pcap gapRead
        old terminal gap P amp wind angMan fs capRead field original switched)
  let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
  let y:Ang none:=Classical.choice (angNE none)
  have Y:(c none,y)∈(B.log none).target:=by
    rw [B.target none]
    exact ⟨(rh none).trans (later none),mem_univ _⟩
  have anchor:=c30rTod5_the_actual_harmonic_seam_anchors_the_literal_future_observer_of_the_same_already_chosen_sharp_filling
    B.log c φ none y Y apart X A L R (sides none) δ W Pcap (funext install) outer old terminal
    j J A' F U cj same Uread
  exact ⟨j,J,F,U,D',u,T,cj,oldRead,same,joint,lor,Uread,Ucontinuous,seed,branch,path,corePaths,anchor⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_path_ready_sharp_filling_saves_the_fixed_original_core_arrival_clock_with_its_own_seed_and_outer_anchor
