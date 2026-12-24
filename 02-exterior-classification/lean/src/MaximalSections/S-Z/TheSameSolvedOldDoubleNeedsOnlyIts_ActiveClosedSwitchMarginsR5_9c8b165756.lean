import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheSamePhysicalFillingWithHeterogeneousNativeEndAnglesConsumesItsFixedOriginalTwoPagePathBookAndProducesTheOldMaximalGraph
import C30RTod5EveryFixedCompactOriginalCausalFootprintStaysInTheUnchangedSideOfAnyActualLaterPhysicalFilling

import C30RTod5TheSameActualLatePhysicalCutConsumesItsChosenFiniteCausalTestsAndProducesItsOwnOriginalMaximalSeedR3
import C30RTod5TheSameActualLongSignedBandRequiresItsPhysicalSwitchTestOnlyOnTheTrueClosedCutoffInterval
import C30RTod5TheSameLongEndBandUsesTheExactUnroundedCorotationOfItsRetainedOriginalPageEvenWhenItsWrittenSignedCoordinateClipsR3

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} [Fintype (Option I)] {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)

/-- On one genuine fixed filled double, the causal solver asks for
the unrounded directions of the original deep collars and for the
strict sign on the actual closed transition bands. At a cap the
geometry itself produces the strictly negative time direction.
In particular there is no sign assumption on a merely open
extension of the cutoff or on a clipped original radius. -/
theorem c30rTod5_the_real_unrounded_old_end_directions_and_closed_switches_produce_the_actual_normalized_old_graph_on_the_same_compact_double
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀ (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c h:Idx→ℝ)
    (rh:∀i,B.base i<h i)(hb:∀i,h i≤b i)(bc:∀i,b i+1+Real.log 8<c i)
    (apart:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
    (price:∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x)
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
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (P:C30RTod5OriginalAngularCapSeed R S₀)(labels:R.label=Sigma.fst)(small:∀i,R.hi i<1)
    (scaledInner:∀i,P.kind i=.degenerate→
      R.hi i=P.gapUnits i*(3*P.scale i/4) ∧ P.scale i=4*Real.exp (-(c i)) ∧
      ∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-(c i))))
    (old:Bool×Q)(terminal:Aw)
    (z:SpaceModel)(zD:H.selectedEnd.ι z∈H.outside)
    (core:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore N (c30rTod5SameOriginalCut B.log h)))
    (O:Set Q)(OO:IsOpen O)(OK:O⊆(c30rTod5SameOriginalCut B.log c))(UO:c30rTod5SameOriginalCut B.log h⊆O)
    (keep:∀q (qO:q∈O),(⟨q,OK qO⟩:(c30rTod5SameOriginalCut B.log c))∉R.baseClosed)
    (tube:∀x (xx:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior xx⟩∈O)
    (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let x:=(N.product (0,q)).val;H.g x (H.T x) (H.T x)<0)
    (outerSrc:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈(B.log none).source)
    (head:(B.log none (H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩)).1=h none)
    (F:∀i:Idx,StationaryFlow (Ang i))
    (fix:∀t y,(F none).eval t y=y)
    (angMan:letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))
    (angNE:∀i:Idx,Nonempty (Ang i))(angC:∀i:Idx,CompactSpace (Ang i))
    (fs:letI:=B.ch;∀ i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞ (fun w:ℝ×Ang i=>(F i).eval w.1 w.2))
    (room:∀i,Ang i→Set (Ang i))(rooms:∀i y,∃j,y∈room i j)
    (inside:∀i j,room i j⊆(B.angle i j).source)(amp wind:Idx→ℝ),
    letI:=B.ch
    let d:(c30rTod5SameOriginalCut B.log c)→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let p₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
    (∀j x,x∈R.physicalRoom (.cap j)→
      Z.actualTensor 1 (.inr j) (C.chart (.inr j) x)=P.producesIntrinsicCaps.writtenModel j 1 (C.chart (.inr j) x))→
    (∀i j y,y∈(B.angle i j).source→
      let Dθ:=mfderiv 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) (B.angle i j) y
      let v:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
      P.Y ⟨i,j⟩ (1,B.angle i j y)=amp i • Dθ v ∧ P.W ⟨i,j⟩ (1,B.angle i j y)=wind i • Dθ v)→
    (∀ (i:Idx) s, h i≤s→∀y:Ang i,
      let m:=P.timeUnits i*(match P.kind i with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>amp i
        | .degenerate=>amp i+Real.exp (-s)*wind i)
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
        (∀ (q:(c30rTod5SameOriginalCut B.log c)) (s:Bool),0<d q→j (actualFillingDoubleIncl d s q)=.inl (s,q.val)) ∧
        (∀ s∈S₀,∀ x y,F'.G s x y=Z.actualTensor s (j x) y) ∧
        ∃ D' : ActualFillingNativeADMAtlas A',
          (∀ x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F'.G 1 x y) ∧
          (∀ t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0) ∧
          (∀ x y,y∈(A'.chart x).target→∀ i : Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0) ∧
          (∀ t x y,y∈(A'.chart x).target→∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            ∀ a b,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) a b=
              graphMinkowskiPair (E a) (E b)) ∧
          ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ s := by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro L b c h rh hb bc apart φ p v price ratio X A R sides scales src cod read S₀ W P labels small scaledInner old terminal
    z zD core O OO OK UO keep tube zO calm outerSrc head F fix angMan angNE angC fs room rooms inside amp wind
  letI:=B.ch
  intro d D C cs Z q₀ p₀ cap field oldTest switchTest
  letI:ChartedSpace SpaceModel D:=cs
  letI:∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i):=angMan
  have early:∀i,(B.base i+h i)/2<h i:=fun i=>by linarith only [rh i]
  have earlier:∀i,B.base i<(B.base i+h i)/2:=fun i=>by linarith only [rh i]
  have lc:∀i,h i<c i:=by
    intro i
    have h₀:=Real.log_nonneg (show (1:ℝ)≤8 by norm_num)
    linarith only [bc i,hb i,h₀]
  have price':∀i,StrictAnti (φ i) ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i):=fun i=>
    ⟨(price i).2.1,(price i).2.2.2.1,(price i).2.2.2.2.1⟩
  apply c30rTod5_one_fixed_actual_late_filling_with_its_true_finite_causal_tests_keeps_the_solved_old_height_and_its_unchanged_physical_ADM_carrier
    N Qe B L b c h rh hb bc apart φ p v price ratio X A R sides scales src cod read W old terminal
    z zD core O OO OK UO keep tube zO calm outerSrc head F fix angMan angNE angC fs
  intro long G V smooth exactRead
  have dep (i:Idx)(w:ℝ×Ang i)(wh:w.1∈Icc (0:ℝ) 1):
      h i≤(long i).extended.symm |(long i).ψ (h i)*(1-2*w.1)|:=
    (c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
      (long i) (h i) (early i) (lc i) w.1 wh).2.2.2.2.1
  have atDepth (i:Idx)(w:ℝ×Ang i)(wv:w∈V i)(wh:w.1∈Icc (0:ℝ) 1):
      B.log i (G i w).val.2.val=((long i).extended.symm |(long i).ψ (h i)*(1-2*w.1)|,w.2):=by
    let s:ℝ:=(long i).extended.symm |(long i).ψ (h i)*(1-2*w.1)|
    have hs:(s,w.2)∈(B.log i).target:=by
      rw [B.target i]
      exact ⟨(rh i).trans_le (dep i w wh),mem_univ _⟩
    rw [(exactRead i w wv).2.1]
    exact (B.log i).right_inv hs
  let ξ(i:Idx)(x:ℝ):ℝ:=(long i).factor*((long i).ψ (h i)*(1-2*x))
  let m(i:Idx)(x:ℝ):ℝ:=c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i)
      (P.gapUnits i) (amp i) (wind i) (ξ i x)
  obtain ⟨ms,tangents⟩:=
    c30rTod5_the_same_long_band_consumes_switch_signs_only_between_its_two_literal_cutoff_radii
      W P old terminal B.log B.base (fun i=>(B.base i+h i)/2) b c h earlier B.target φ p price' long
      B.angle room rooms inside B.angleSmooth src read labels sides small G V exactRead F fs amp wind
      (fun i=>(smooth i).2) cap field
      (by
        intro i w wi wb u raw C₀
        let s:ℝ:=(long i).extended.symm |(long i).ψ (h i)*(1-2*w.1)|
        have hq:(G i w).val.2∈R.side i:=by
          rw [sides i]
          change (G i w).val.2.val∈(B.log i).source
          have hmem:(s,w.2)∈(B.log i).target:=by
            rw [B.target i]
            exact ⟨(rh i).trans_le (dep i w wb),mem_univ _⟩
          rw [(exactRead i w wi).2.1]
          exact (B.log i).map_target hmem
        have hg:R.hi i<d (G i w).val.2:=by
          apply lt_of_not_ge
          intro bad
          exact raw.2 (mem_iUnion.mpr ⟨i,hq,bad⟩)
        have hz:d (G i w).val.2=min 1 |ξ i w.1|:=by
          let z:ℝ:=(long i).ψ (h i)*(1-2*w.1)
          have eq: (G i w).val.1=(if 0≤z then (1:ℝ) else -1)*min 1 ((long i).factor*|z|):=(exactRead i w wi).2.2
          have p:0≤min 1 ((long i).factor*|z|):=le_min zero_le_one (mul_nonneg (long i).positiveFactor.le (abs_nonneg _))
          rw [←actualFillingDouble_abs_coordinate d A.dnonneg (G i w),eq,abs_mul,abs_of_nonneg p]
          have a:|(if 0≤z then (1:ℝ) else -1)|=1:=by split <;> norm_num
          rw [a,one_mul]
          change min 1 ((long i).factor*|z|)=min 1 |(long i).factor*z|
          exact congrArg (min 1) (((abs_mul (long i).factor z).trans
            (congrArg (fun t:ℝ=>t*|z|) (abs_of_pos (long i).positiveFactor))).symm)
        have same:m i w.1=P.timeUnits i*(match P.kind i with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>amp i
          | .degenerate=>amp i+Real.exp (-s)*wind i):=by
          cases eqK:P.kind i with
          | asymptoticallyFlat => simp [m,c30rTod5TrueCapPhaseSpeed,eqK]
          | nondegenerate => simp [m,c30rTod5TrueCapPhaseSpeed,eqK]
          | degenerate =>
            obtain ⟨hi,scale,read⟩:=scaledInner i eqK
            have exactSpeed := c30rTod5_the_old_part_of_the_true_long_band_reads_its_literal_unrounded_phase_at_its_own_original_end_depth
              (long i) .degenerate (P.timeUnits i) (amp i) (wind i) (P.gapUnits i) (P.scale i) w.1
              (P.gapUnitsPos i) (P.scalePos i) (h i) (early i) (lc i) wb (d (G i w).val.2)
              (by rw [←hi];exact hg) (fun _=>⟨scale,read⟩) hz.le
            simpa only [m,ξ,s,eqK] using exactSpeed
        have eq:C₀=(fun t=>(N.product (t,(B.log i).symm (s,(F i).eval
          (-(P.timeUnits i*(match P.kind i with
            | .asymptoticallyFlat=>0
            | .nondegenerate=>amp i
            | .degenerate=>amp i+Real.exp (-s)*wind i))*t) w.2))).val):=by
          funext t
          change (N.product (t,(B.log i).symm (s,(F i).eval (-(m i w.1)*t) w.2))).val=_
          rw [same]
        change H.g (C₀ 0) (velocity C₀ 0) (velocity C₀ 0)<0
        rw [eq]
        exact oldTest i s (dep i w wb) w.2)
      (by
        intro i j w wi wb wj u sw lo hi
        have exactD:=atDepth i w wi wb
        exact switchTest i j (G i w) u sw lo hi
          (by rw [exactD];exact dep i w wb) (by rw [exactD];exact wj))
  exact ⟨m,ms,fun i w ww=>tangents i w ((smooth i).1 ww) ww.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_unrounded_old_end_directions_and_closed_switches_produce_the_actual_normalized_old_graph_on_the_same_compact_double
