import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheSamePhysicalFillingWithHeterogeneousNativeEndAnglesConsumesItsFixedOriginalTwoPagePathBookAndProducesTheOldMaximalGraph
import C30RTod5EveryFixedCompactOriginalCausalFootprintStaysInTheUnchangedSideOfAnyActualLaterPhysicalFilling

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

/-- Solve the original maximal graph on one literal compact double.
Its sided topology, actual attaching band, exact retained old
charts and their stationary metric are read from the very same
physical cutoff. The causal window is chosen on an earlier compact
original cut; its time allowance never includes the artificial join. -/
theorem c30rTod5_one_fixed_actual_late_filling_with_its_true_finite_causal_tests_keeps_the_solved_old_height_and_its_unchanged_physical_ADM_carrier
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
    (fs:letI:=B.ch;∀ i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞ (fun w:ℝ×Ang i=>(F i).eval w.1 w.2)),
    letI:=B.ch
    let d:(c30rTod5SameOriginalCut B.log c)→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let p₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
    (∀ (long:∀ i,C30RTod5PhysicalLongRadialBand (φ i) (p i) ((B.base i+h i)/2) (b i) (c i))
      (G:∀i,ℝ×Ang i→D)(V:∀i,Opens (ℝ×Ang i)),
      (∀i,Icc (0:ℝ) 1×ˢ(univ:Set (Ang i))⊆V i ∧
        ContMDiffOn (RModel.prod 𝓘(ℝ,Nov i)) CutModel ∞ (G i) (V i))→
      (∀i z,z∈V i→
        let t:=(long i).ψ (h i)*(1-2*z.1)
        |t|<1 ∧ (G i z).val.2.val=(B.log i).symm ((long i).extended.symm |t|,z.2) ∧
        (G i z).val.1=(if 0≤t then 1 else -1)*min 1 ((long i).factor*|t|))→
      ∃ m:Idx→ℝ→ℝ,(∀i,ContDiff ℝ ∞ (m i)) ∧
        ∀i (w:ℝ×Ang i),w∈Icc (0:ℝ) 1×ˢ(univ:Set (Ang i))→
          ∃ j,G i w∈(C.chart j).source ∧
            let Y₀:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t w.2) 0 (1:ℝ)
            let vel:=(-m i w.1) • mfderiv (RModel.prod 𝓘(ℝ,Nov i)) CutModel (G i) w (0,Y₀)
            let col:=actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart j) (G i w) vel)
            actualFillingPair4 (Z.actualTensor 1 j (C.chart j (G i w))) col col<0) →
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
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  intro L b c h rh hb bc apart φ p v price ratio X A R sides scales src cod read S₀ W old terminal
    z zD core O OO OK UO keep tube zO calm outerSrc head F fix angMan angNE angC fs
  letI:=B.ch
  intro d D C cs Z q₀ p₀ pay
  letI:ChartedSpace SpaceModel D:=cs
  letI:∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i):=angMan
  letI:∀i:Idx,Nonempty (Ang i):=angNE
  letI:∀i:Idx,CompactSpace (Ang i):=angC
  letI:CompactSpace (c30rTod5SameOriginalCut B.log c):=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace (c30rTod5SameOriginalCut B.log c):=isConnected_iff_connectedSpace.mp X.connectedCut
  have xc:CompactSpace D:=actualFillingDouble_compact d A.dcont
  have xn:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  have xt:T2Space D:=inferInstance
  have xs:SecondCountableTopology D:=inferInstance
  obtain ⟨long,U,G,V,uc,_kept,image,smooth,front,edges,whole,exactRead⟩:=
    c30rTod5_each_actual_physical_cap_family_can_read_its_long_real_signed_bands_at_any_fixed_earlier_original_rim
      B L b c h rh hb bc apart φ p v price ratio X A R W.nativeEnter W.native sides scales src cod read
  obtain ⟨m,ms,sign⟩:=pay long G V smooth exactRead
  let y₀:Ang none:=(B.log none q₀).2
  have ends:=edges none ⟨q₀,OK zO⟩ outerSrc head
  obtain ⟨j,J,F',charts,raw,slots,_,D',u,one,temporal,cross,frames,branch,sol⟩:=
    c30rTod5_the_same_actual_compact_fill_with_heterogeneous_physical_ends_has_its_original_old_maximal_seed_from_the_fixed_causal_core
      W X.continuousRadius old terminal xc xn xt xs (c30rTod5SameOriginalCut B.log h) z core O OO OK keep tube zD zO calm
      U uc (fun q Qq=>by apply UO; rw [←image]; exact ⟨q,Qq,rfl⟩) image F fs G V
      (fun i=>(smooth i).1) m ms (fun i y=>(front i y).1) whole none y₀
      (fun t=>fix t y₀) ends.1 ends.2 (fun i=>(smooth i).2) sign
  exact ⟨j,J,F',u,sol,charts,raw,slots,D',one,temporal,cross,frames,branch⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_actual_late_filling_with_its_true_finite_causal_tests_keeps_the_solved_old_height_and_its_unchanged_physical_ADM_carrier

