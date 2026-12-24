import C30RTod5TheSameSolvedOldDoubleNeedsOnlyItsRealUnroundedOldEndDirectionAndItsActiveClosedSwitchMarginsR5
import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR3

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)

set_option maxHeartbeats 0 in
/-- This is the literal finite solver of each installed late cut,
with its original radial gaps, angles, material phase and actual
uncut core. Only the true old and active switch velocities remain
to be checked on this selected physical carrier. A new filling or
an independently prespecified physical overlap is not used. -/
theorem c30rTod5_every_actual_installed_late_cut_solves_its_old_maximal_section_with_the_same_phase_calibrated_radii_and_only_its_actual_two_physical_signs
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    ∀ (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (kind:Idx→C30RTod5OriginalCapType)(κ:Idx→ℝ)(AF:kind none=.asymptoticallyFlat)
    (old:Bool×Q)(terminal:Aw)
    (installed:C30RTod5NativeCofinalPhysicalCapsAreInstalled Book B a L N Qe G kind κ old terminal)
    (apart:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (F:∀i:Idx,StationaryFlow (Ang i))(fix:∀t y,(F none).eval t y=y)
    (angMan:∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))
    (angNE:∀i:Idx,Nonempty (Ang i))(angC:∀i:Idx,CompactSpace (Ang i))
    (fs:∀i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞ (fun w:ℝ×Ang i=>(F i).eval w.1 w.2))
    (room:∀i,Ang i→Set (Ang i))(rooms:∀i y,∃j,y∈room i j)
    (inside:∀i j,room i j⊆(B.angle i j).source)(amp wind:Idx→ℝ)
    (phase:∀i s y,
      let v:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
      G.Yfield i s y=amp i • v ∧ G.Wfield i s y=wind i • v)
    (h:Idx→ℝ)(rh:∀i,B.base i<h i)(n:ℕ)
    (z:SpaceModel)(zD:H.selectedEnd.ι z∈H.outside)
    (core:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore N (c30rTod5SameOriginalCut B.log h)))
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩;let x:=(N.product (0,q)).val
      H.g x (H.T x) (H.T x)<0)
    (outerSrc:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈(B.log none).source)
    (head:(B.log none (H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩)).1=h none),
    let b:Idx→ℝ:=fun i=>max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
    let c:Idx→ℝ:=fun i=>b i+1+Real.log 8+1
    let K:=c30rTod5SameOriginalCut B.log c
    (∀i,h i≤b i)→∀ (O:Set Q)(Oo:IsOpen O)(OK:O⊆K)(UO:c30rTod5SameOriginalCut B.log h⊆O),
    (∀q∈O,∀i,q∈(B.log i).source→(B.log i q).1<b i)→
    (∀x (hx:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior hx⟩∈O)→
    ∀ (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O),
    ∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log c φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
      (P:C30RTod5OriginalAngularCapSeed R S₁)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁),
      (∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
        (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x) ∧
      (∀i x,let sg:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
        p i x=v i*(Real.exp (sg*x)-Real.exp (sg*c i))) ∧
      (∀i,R.lo i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then P.scale i else P.scale i/4) ∧
        R.hi i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 2*P.scale i else 3*P.scale i/4)) ∧
      (∀i,R.hiOpen i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 5*P.scale i/2 else P.scale i)) ∧
      (∀i s,p i s=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then Real.exp (c i)-Real.exp s else
        Real.exp (-s)-Real.exp (-(c i)))) ∧
      R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (B.log i).source) ∧
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source) ∧
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val) ∧
      (∀i,P.kind i=kind i ∧ P.κ i=κ i ∧
        P.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i) ∧
        P.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹ ∧
        P.timeUnits i=(if c30rTod5IsOriginalAFLabel i then N.a else 1)) ∧
      (∀j z,P.Γ j z=G.capGamma B.angle j z ∧ P.γ j z=G.capScreen B.angle j z ∧
        P.Y j z=G.capY B.angle j z ∧ P.W j z=G.capW B.angle j z) ∧
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j) ∧
      (∀q (hq:q∈O),(⟨q,OK hq⟩:K)∉R.baseClosed) ∧
      let d:K→ℝ:=X.radius∘Subtype.val
      let D:=ActualFillingDouble d
      let C:=A.closedWrittenDoubleCover.repackNative L
      let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
      let Z:=W.actualWholePhysicalFill old terminal
      let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let p₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
      (∀ q:K,q∉R.baseClosed→∀ b₀ p,q.val∈(extChartAt CutModel p).source→
        let x:=actualFillingDoubleIncl d b₀ q
        let i:C30RTod5SignedFillIndex H Aw:=.inl (b₀,p)
        x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧
        ∀s:ℝ,Z.actualTensor 1 i (C.chart i x)=
          c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (s,(extChartAt CutModel p) q.val))) ∧
      ((∀ (i:Idx) s,h i≤s→∀y:Ang i,
        let m:=match kind i with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>amp i
          | .degenerate=>amp i+Real.exp (-s)*wind i
        let curve:ℝ→M:=fun t=>(N.product (t,(B.log i).symm (s,(F i).eval (-m*t) y))).val
        H.g (curve 0) (velocity curve 0) (velocity curve 0)<0)→
       (∀i j x u,x∈R.physicalRoom (.switch ⟨i,j⟩ u)→R.lo i≤d x.val.2→d x.val.2≤R.hi i→
         h i≤(B.log i x.val.2.val).1→(B.log i x.val.2.val).2∈room i j→
         let y:=C.chart (.inr ⟨i,j⟩) x
         let V:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (1,y)))
         actualFillingPair4 (Z.actualTensor 1 (.inr ⟨i,j⟩) y) V V<0)→
       ∃ (j:D→C30RTod5SignedFillIndex H Aw)(J:∀x,x∈(C.chart (j x)).source),
        let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
        ∃ (F':C30RTod5ActualSameFillingSharpFamily A') (u:D→ᵇℝ),
          C30RTod5ActualNormalizedSharpZero F' p₀ 1 u ∧
          (∀ x,A'.chart x=C.chart (j x)) ∧
          (∀ (q:K) (s:Bool),0<d q→j (actualFillingDoubleIncl d s q)=.inl (s,q.val)) ∧
          (∀ s∈S₁,∀ x y,F'.G s x y=Z.actualTensor s (j x) y) ∧
          ∃ D' : ActualFillingNativeADMAtlas A',
            (∀ x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F'.G 1 x y) ∧
            (∀ t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0) ∧
            (∀ x y,y∈(A'.chart x).target→∀ i : Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0) ∧
            (∀ t x y,y∈(A'.chart x).target→∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
              ∀ a b,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) a b=graphMinkowskiPair (E a) (E b)) ∧
            ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ s):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  intro G kind κ AF old terminal installed apart F fix angMan angNE angC fs room rooms inside amp wind phase h rh n
    z zD core calm outerSrc head b c K hb O Oo OK UO before tube zO
  have ready:=installed n
  obtain ⟨φ,p,v,X,A,R,P,W,early,ratio,price,scales,label,sides,src,cod,read,shape,fields,model,temporal,cap,unchanged⟩:=ready
  have bc:∀i,b i+1+Real.log 8<c i:=fun i=>by dsimp only [c];linarith
  have hiOpen:∀i,R.hiOpen i=
      (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹*
        (if c30rTod5IsOriginalAFLabel i then 5*c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)/2
          else c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)):=fun i=>(scales i).2.2
  have small:∀i,R.hi i<1:=by
    intro i
    let a':=b i+1/2
    have b':b i<a':=by dsimp only [a'];linarith
    have c':a'+Real.log 8<c i:=by dsimp only [a',c];linarith
    have tiny:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
      (c30rTod5IsOriginalAFLabel i) (b i) a' (c i) b' c'
    exact ((R.hiLtOpen i).trans_le (hiOpen i).le).trans
      (tiny.2.2.2.2.2.2.2.2.1.trans tiny.2.2.2.2.2.2.2.2.2.1)
  have keep:∀q (hq:q∈O),(⟨q,OK hq⟩:K)∉R.baseClosed:=by
    intro q hq Hq
    obtain ⟨i,qi,bad⟩:=mem_iUnion.mp Hq
    have srcq:q∈(B.log i).source:=by rw [sides i] at qi;exact qi
    have ph:1≤φ i ((B.log i q).1):=(price i).2.2.2.1.ge.trans ((price i).2.1.antitone (before q hq i srcq).le)
    have eq:X.radius q=1:=by rw [X.exactClippedRadius i q srcq,min_eq_left (ph.trans (le_max_right _ _))]
    change X.radius q≤R.hi i at bad
    rw [eq] at bad
    exact (small i).not_ge bad
  have cutBands:∀i,R.lo i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then P.scale i else P.scale i/4) ∧
      R.hi i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 2*P.scale i else 3*P.scale i/4):=by
    intro i
    rw [(shape i).2.2.2.1,(shape i).2.2.1]
    exact ⟨(scales i).1,(scales i).2.1⟩
  have inner:∀i,P.kind i=.degenerate→
      R.hi i=P.gapUnits i*(3*P.scale i/4) ∧ P.scale i=4*Real.exp (-(c i)) ∧
      ∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-(c i))):=by
    intro i ki
    have noAF:c30rTod5IsOriginalAFLabel i=false:=by
      cases i with
      | none=>rw [(shape none).1,AF] at ki;cases ki
      | some i=>rfl
    have sc:P.scale i=4*Real.exp (-(c i)):=by rw [(shape i).2.2.1,noAF];rfl
    refine ⟨by simpa only [noAF,Bool.false_eq_true,if_false] using (cutBands i).2,sc,?_⟩
    have gapEq:c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i)=
        Real.exp (-(b i))-Real.exp (-(c i)):=by rw [noAF];rfl
    have row(s:ℝ):φ i s=v i*(Real.exp (-s)-Real.exp (-(c i))):=by
      rw [←(price i).2.2.2.2.2 s]
      simpa only [noAF,Bool.false_eq_true,if_false,neg_one_mul] using (ratio i).2.2 s
    have one:v i*(Real.exp (-(b i))-Real.exp (-(c i)))=1:=(row (b i)).symm.trans (price i).2.2.2.1
    have bz:Real.exp (-(b i))-Real.exp (-(c i))≠0:=by intro e;rw [e,mul_zero] at one;norm_num at one
    have gv:v i=P.gapUnits i:=by
      rw [(shape i).2.2.2.1,gapEq]
      simpa only [one_div] using ((eq_div_iff bz).mpr one)
    intro s
    rw [row s,gv]
  have openBands:∀i,R.hiOpen i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 5*P.scale i/2 else P.scale i):=by
    intro i
    rw [(shape i).2.2.2.1,(shape i).2.2.1]
    exact hiOpen i
  have calibrated:∀i s,p i s=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then Real.exp (c i)-Real.exp s else
      Real.exp (-s)-Real.exp (-(c i))):=by
    intro i s
    have atStart:p i (b i)=1:=((price i).2.2.2.2.2 (b i)).trans (price i).2.2.2.1
    cases i with
    | none =>
      have form(t:ℝ):p none t=v none*(Real.exp t-Real.exp (c none)):=by
        simpa [c30rTod5IsOriginalAFLabel] using (ratio none).2.2 t
      have one:v none*(Real.exp (b none)-Real.exp (c none))=1:=(form (b none)).symm.trans atStart
      have nz:Real.exp (b none)-Real.exp (c none)≠0:=by intro h;rw [h,mul_zero] at one;norm_num at one
      have gap:P.gapUnits none=(Real.exp (c none)-Real.exp (b none))⁻¹:=(shape none).2.2.2.1
      have g:v none= -P.gapUnits none:=by
        rw [gap,show Real.exp (c none)-Real.exp (b none)= -(Real.exp (b none)-Real.exp (c none)) by ring,inv_neg,neg_neg]
        exact by simpa only [one_div] using ((eq_div_iff nz).mpr one)
      rw [form,g]
      change -P.gapUnits none*(Real.exp s-Real.exp (c none))=P.gapUnits none*(Real.exp (c none)-Real.exp s)
      ring
    | some i =>
      have form(t:ℝ):p (some i) t=v (some i)*(Real.exp (-t)-Real.exp (-(c (some i)))):=by
        simpa only [c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false,neg_one_mul] using (ratio (some i)).2.2 t
      have one:v (some i)*(Real.exp (-(b (some i)))-Real.exp (-(c (some i))))=1:=(form (b (some i))).symm.trans atStart
      have nz:Real.exp (-(b (some i)))-Real.exp (-(c (some i)))≠0:=by intro h;rw [h,mul_zero] at one;norm_num at one
      have g:v (some i)=P.gapUnits (some i):=by
        rw [(shape (some i)).2.2.2.1]
        simpa only [c30rTod5PhysicalDepthGap,c30rTod5PhysicalDepthRadius,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false,one_div] using ((eq_div_iff nz).mpr one)
      simp only [form,g,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false]
  let d:K→ℝ:=X.radius∘Subtype.val
  let D:=ActualFillingDouble d
  let C:=A.closedWrittenDoubleCover.repackNative L
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  let Z:=W.actualWholePhysicalFill old terminal
  let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
  let p₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
  refine ⟨φ,p,v,X,A,R,P,W,price,fun i=>(ratio i).2.2,cutBands,openBands,calibrated,label,sides,src,read,shape,fields,model,keep,unchanged,?_⟩
  intro off applySwitch
  apply c30rTod5_the_real_unrounded_old_end_directions_and_closed_switches_produce_the_actual_normalized_old_graph_on_the_same_compact_double
    N Qe B L b c h rh hb bc apart φ p v price (fun i=>(ratio i).2.2) X A R sides hiOpen src cod read W
    P label small inner old terminal z zD core O Oo OK UO keep tube zO calm outerSrc head
    F fix angMan angNE angC fs room rooms inside amp wind cap
  · intro i j y hy
    have inv := (B.angle i j).left_inv hy
    have values:=fields ⟨i,j⟩ (1,B.angle i j y)
    have real:=phase i 1 y
    rcases values with ⟨_,_,Y,W⟩
    rw [Y,W]
    let θ:=B.angle i j
    let A₀ : Nov i→L[ℝ]Ω:=mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) θ y
    let v₀ : Nov i:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
    change G.Yfield i 1 y=amp i • v₀ ∧ G.Wfield i 1 y=wind i • v₀ at real
    change (mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) θ (θ.symm (θ y)) (G.Yfield i 1 (θ.symm (θ y))):Ω)=amp i • A₀ v₀ ∧
      (mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) θ (θ.symm (θ y)) (G.Wfield i 1 (θ.symm (θ y))):Ω)=wind i • A₀ v₀
    refine ⟨?_,?_⟩
    · exact (congrArg (fun x:Ang i=>(mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) θ x (G.Yfield i 1 x):Ω)) inv).trans
        ((congrArg (fun w:Nov i=>A₀ w) real.1).trans (A₀.map_smul (amp i) v₀))
    · exact (congrArg (fun x:Ang i=>(mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) θ x (G.Wfield i 1 x):Ω)) inv).trans
        ((congrArg (fun w:Nov i=>A₀ w) real.2).trans (A₀.map_smul (wind i) v₀))
  · intro i s hS y m₀ curve
    have m:P.timeUnits i*(match P.kind i with
            | .asymptoticallyFlat=>0
            | .nondegenerate=>amp i
            | .degenerate=>amp i+Real.exp (-s)*wind i) =
          (match kind i with
            | .asymptoticallyFlat=>0
            | .nondegenerate=>amp i
            | .degenerate=>amp i+Real.exp (-s)*wind i):=by
      cases i with
      | none =>
        rw [(shape none).1,AF]
        exact mul_zero _
      | some i =>
        rw [(shape (some i)).1,(shape (some i)).2.2.2.2]
        simp only [c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false,one_mul]
    have same:curve=(fun t:ℝ=>(N.product (t,(B.log i).symm (s,(F i).eval
        (-(match kind i with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>amp i
          | .degenerate=>amp i+Real.exp (-s)*wind i)*t) y))).val):=by
      exact congrArg (fun α:ℝ=>fun t:ℝ=>(N.product (t,(B.log i).symm (s,(F i).eval (-α*t) y))).val) m
    change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
    rw [same]
    exact off i s hS y
  · exact applySwitch

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_installed_late_cut_solves_its_old_maximal_section_with_the_same_phase_calibrated_radii_and_only_its_actual_two_physical_signs