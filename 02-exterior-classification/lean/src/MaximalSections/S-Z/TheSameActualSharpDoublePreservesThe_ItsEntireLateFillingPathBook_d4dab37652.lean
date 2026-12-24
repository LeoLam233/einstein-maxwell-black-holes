
import C30RTod5TheSameChosenClosedSharpCausalBookRetainsItsOwnMovingComparisonFutureColumnAtEveryActualPoint
import C30RTod5TheEntireActualWalkingBandHasItsOriginalTemporalClockOnEveryRetainedAndInstalledPointR4
import C30RTod5TheActualTwoCoreCopiesAndMeasuredEndBandsAssembleOneGenuinePositiveFillingPathBookAndItsOwnOldSeedR2
import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4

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
theorem c30rTod5_the_original_causal_core_keeps_its_same_fixed_travel_clock_inside_every_actual_late_sharp_path_book_and_maximal_seed
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (δ:ℝ)(δ0:0≤δ)(m:Idx→ℝ)
    (clock:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c h:Idx→ℝ)
    (rh:∀i,B.base i<h i)(mh:∀i,m i≤h i)(hb:∀i,h i≤b i)(bc:∀i,b i+1+Real.log 8<c i)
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
    (old:Bool×Q)(terminal:Aw)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (buffer:∀i,IsClosed {q:c30rTod5SameOriginalCut B.log c | q∈R.side i ∧ X.radius q.val≤R.observerBufferRadius i})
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
    (P:∀i:Idx,StationaryFlow (Ang i))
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
    (∀ (long:∀ i,C30RTod5PhysicalLongRadialBand (φ i) (p i) ((B.base i+h i)/2) (b i) (c i))
      (G:∀i,ℝ×Ang i→D)(V:∀i,Opens (ℝ×Ang i)),
      (∀i,Icc (0:ℝ) 1×ˢ(univ:Set (Ang i))⊆V i ∧
        ContMDiffOn (RModel.prod 𝓘(ℝ,Nov i)) CutModel ∞ (G i) (V i))→
      (∀i z,z∈V i→
        let t:=(long i).ψ (h i)*(1-2*z.1)
        |t|<1 ∧ (G i z).val.2.val=(B.log i).symm ((long i).extended.symm |t|,z.2) ∧
        (G i z).val.1=(if 0≤t then 1 else -1)*min 1 ((long i).factor*|t|))→
      ∃ m:Idx→ℝ→ℝ,(∀i,ContDiff ℝ ∞ (m i)) ∧
        ∀s∈Icc δ (1:ℝ),∀i (w:ℝ×Ang i),w.1∈Icc (0:ℝ) 1→
          ∃ j,G i w∈(C.chart j).source ∧
            let Y₀:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(P i).eval t w.2) 0 (1:ℝ)
            let vel:=(-m i w.1) • mfderiv (RModel.prod 𝓘(ℝ,Nov i)) CutModel (G i) w (0,Y₀)
            let col:=actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart j) (G i w) vel)
            actualFillingPair4 (Z.actualTensor s j (C.chart j (G i w))) col col<0)→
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
        ∀b:Bool,∀s:Icc δ (1:ℝ),∀q:K,q.val∈c30rTod5SameOriginalCut B.log h→
          let p₁:=actualFillingDoubleIncl d b ⟨q₀,OK zO⟩
          let x:=actualFillingDoubleIncl d b q
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T₀,p₁) (0,x) ∧
          C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T₀,p₁):=by
  classical
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:=B.ch
  intro K d D C cs Z q₀ p₀ T₀ pay
  letI:ChartedSpace SpaceModel D:=cs
  letI:∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i):=angMan
  letI:∀i:Idx,Nonempty (Ang i):=angNE
  letI:∀i:Idx,CompactSpace (Ang i):=angC
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp X.connectedCut
  have xc:CompactSpace D:=actualFillingDouble_compact d A.dcont
  have xn:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  have xt:T2Space D:=inferInstance
  have xs:SecondCountableTopology D:=inferInstance
  obtain ⟨long,U,G,V,_,_,image,smooth,front,edges,whole,exactRead⟩:=
    c30rTod5_each_actual_physical_cap_family_can_read_its_long_real_signed_bands_at_any_fixed_earlier_original_rim
      B L b c h rh hb bc apart φ p v price ratio X A R W.nativeEnter W.native sides scales src cod read
  obtain ⟨α,αS,direction⟩:=pay long G V smooth exactRead
  obtain ⟨j,J,F,N',D',cj,jOld,same,joint,lor,time,d1,dt,cross,frames,wait,paths,Uread,Ucontinuous⟩:=
    c30rTod5_one_actual_sharp_filling_keeps_its_two_copy_causal_core_and_its_literal_continuous_future_affine_column
      δ δ0 W old terminal xc xn xt xs X.continuousRadius gap buffer
      (c30rTod5SameOriginalCut B.log h) z core O OO OK UO keep tube zD zO calm
  let Kb (b:Bool) : Set D := (actualFillingDoubleIncl d b) '' U
  have half(x:D)(hx:x.val.2∈U):x∈Kb true∪Kb false:=by
    have ae:=actualFillingDouble_abs_coordinate d A.dnonneg x
    by_cases q:0≤x.val.1
    · have plus:d x.val.2=x.val.1 := ae.symm.trans (abs_of_nonneg q)
      refine Or.inl ⟨x.val.2,hx,Subtype.ext (Prod.ext ?_ rfl)⟩
      change d x.val.2=x.val.1
      exact plus
    · have v:x.val.1<0:=lt_of_not_ge q
      have minus:-d x.val.2=x.val.1:=by rw [←ae,abs_of_neg v,neg_neg]
      refine Or.inr ⟨x.val.2,hx,Subtype.ext (Prod.ext ?_ rfl)⟩
      change -d x.val.2=x.val.1
      exact minus
  have earlier(i:Idx):(B.base i+h i)/2<h i:=by linarith only [rh i]
  have later(i:Idx):h i<c i:=by
    have l:0≤Real.log (8:ℝ):=Real.log_nonneg (by norm_num)
    linarith only [l,bc i,hb i]
  have tend(s:ℝ)(ss:s∈Icc δ (1:ℝ))(i:Idx)(w:ℝ×Ang i)(wT:w.1∈Icc (0:ℝ) 1):
      ((Z.actualTensor s (j (G i w)) (C.chart (j (G i w)) (G i w)))⁻¹) 0 0<0:=
    c30rTod5_the_whole_real_walking_band_has_the_actual_sharp_time_covector_from_its_original_early_log_head_on_both_retained_and_installed_pages
      W old terminal B m clock i (φ i) (p i) ((B.base i+h i)/2) (b i) (c i) (h i) (long i)
      (rh i) (earlier i) (later i) (mh i) w.1 wT w.2 (G i w)
      (exactRead i w ((smooth i).1 ⟨wT,mem_univ _⟩)).2.1
      (gap _ (N.product (0,(G i w).val.2.val)).property) s ss (j (G i w)) (J (G i w))
  let y₀:Ang none:=(B.log none q₀).2
  have ends:=edges none ⟨q₀,OK zO⟩ outerSrc head
  let p₁:=actualFillingDoubleIncl d false ⟨q₀,OK zO⟩
  let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
  let t₀:=|W.time (H.flow.eval core.a (H.selectedEnd.ι z))|+|W.time (H.flow.eval core.b (H.selectedEnd.ι z))|
  have onCore(b:Bool)(s:Icc δ (1:ℝ))(x:D)(X₀:x∈Kb b):
      C30RTod5TrueSharpFilledTimelikeChain A' F s.val (N' s) (-t₀,actualFillingDoubleIncl d b ⟨q₀,OK zO⟩) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A' F s.val (N' s) (0,x) (t₀,actualFillingDoubleIncl d b ⟨q₀,OK zO⟩):=by
    obtain ⟨q,qU,rfl⟩:=X₀
    have qmem:q.val∈(Subtype.val:K→Q) '' U:=⟨q,qU,rfl⟩
    rw [image] at qmem
    exact paths b s q qmem
  obtain ⟨T,u,seed,branch,path⟩:=
    c30rTod5_the_actual_two_retained_cores_and_all_true_signed_band_directions_give_the_full_path_book_and_the_same_old_maximal_seed
      C δ W.one.1 Z xc xt xs xn A' F N' j J cj same lor time D' d1 dt cross frames
      p₀ p₁ (Kb true) (Kb false) t₀ (wait true) (onCore true) (onCore false)
      P fs G V (fun i r y rv=>(smooth i).1 ⟨rv,mem_univ _⟩) (fun i=>(smooth i).2)
      α αS (fun i y=>half (G i (0,y)) (front i y).1)
      (fun x=>by
        rcases whole x with hu|⟨i,w,hw,ex⟩
        · exact Or.inl (half x hu)
        · exact Or.inr ⟨i,w.1,w.2,hw,ex⟩)
      tend direction none y₀ (fun t=>fix t y₀) ends.1 ends.2
  exact ⟨j,J,F,N',D',u,T,cj,jOld,same,joint,lor,Uread,Ucontinuous,seed,branch,path,paths⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_causal_core_keeps_its_same_fixed_travel_clock_inside_every_actual_late_sharp_path_book_and_maximal_seed
