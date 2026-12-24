import C30RTod5TheSameActuallySolvedOriginalFillingRetainsTheTrueCompleteTwoWayPhysicalPathBookOnBothCopiesAndAcrossEachSignedBandR3
import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheSamePhysicalFillingWithHeterogeneousNativeEndAnglesConsumesItsFixedOriginalTwoPagePathBookAndProducesTheOldMaximalGraph
import C30RTod5EveryFixedCompactOriginalCausalFootprintStaysInTheUnchangedSideOfAnyActualLaterPhysicalFilling
import C30RTod5TheSameActualLatePhysicalCutConsumesItsChosenFiniteCausalTestsAndProducesItsOwnOriginalMaximalSeedR3
import C30RTod5TheSameActualLongSignedBandRequiresItsPhysicalSwitchTestOnlyOnTheTrueClosedCutoffInterval
import C30RTod5TheSameLongEndBandUsesTheExactUnroundedCorotationOfItsRetainedOriginalPageEvenWhenItsWrittenSignedCoordinateClipsR3
import C30RTod5TheSameSolvedOldDoubleNeedsOnlyItsRealUnroundedOldEndDirectionAndItsActiveClosedSwitchMarginsR5
import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR3
import C30RTod5EveryLateInstalledCofinalCutCarriesItsExactOldGraphSolverWithNoIndependentCutOrAngularPhaseR8
import C30RTod5TheActualFarLabelPaysTheOriginalAndInstalledCausalDirectionsForEveryPointBeyondOnePhysicalHeadR4
import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3
import C30RTod5TheChosenActualAngularPhasesAndPhysicalWidthsOfAllOldRimsPayOneEarlyHeadAndEveryLaterOriginalCut
import C30RTod5OneFixedActualHarmonicRimAndItsOriginalCausalWindowStayInsideEveryLaterChosenPhysicalDoubleR3
import C30RTod5EachActualOriginalRimFromTheFourTypeStationaryClockSelectsItsGenuineOldTravelCapR3
import C30RTod5EveryLateActualCofinalPhysicalDoubleOfTheSameStationaryEndBookSolvesItsOriginalMaximalGraphR6
import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR6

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
theorem c30rTod5_one_fixed_actual_late_filling_with_its_true_finite_causal_tests_keeps_the_solved_old_height_and_its_unchanged_physical_ADM_carrier_with_full_path_book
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
          (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ s) ∧
          C30RTod5WholeActualTwoWayFilledPathBook A' D' p₀ := by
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
  obtain ⟨j,J,F',charts,raw,slots,_,D',u,one,temporal,cross,frames,branch,sol,paths⟩:=
    c30rTod5_the_actual_full_two_copy_physical_path_book_and_old_maximal_graph_are_owned_by_the_same_selected_ADM_carrier
      W X.continuousRadius old terminal xc xn xt xs (c30rTod5SameOriginalCut B.log h) z core O OO OK keep tube zD zO calm
      U uc (fun q Qq=>by apply UO; rw [←image]; exact ⟨q,Qq,rfl⟩) image F fs G V
      (fun i=>(smooth i).1) m ms (fun i y=>(front i y).1) whole none y₀
      (fun t=>fix t y₀) ends.1 ends.2 (fun i=>(smooth i).2) sign
  exact ⟨j,J,F',u,sol,charts,raw,slots,D',one,temporal,cross,frames,branch,paths⟩

end
end EMClassification.Tod4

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
theorem c30rTod5_the_real_unrounded_old_end_directions_and_closed_switches_produce_the_actual_normalized_old_graph_on_the_same_compact_double_with_full_path_book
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
          (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ s) ∧
          C30RTod5WholeActualTwoWayFilledPathBook A' D' p₀ := by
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
  apply c30rTod5_one_fixed_actual_late_filling_with_its_true_finite_causal_tests_keeps_the_solved_old_height_and_its_unchanged_physical_ADM_carrier_with_full_path_book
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
theorem c30rTod5_every_actual_installed_late_cut_solves_its_old_maximal_section_with_the_same_phase_calibrated_radii_and_only_its_actual_two_physical_signs_with_full_path_book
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
            (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' p₀ s) ∧
          C30RTod5WholeActualTwoWayFilledPathBook A' D' p₀):=by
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
  apply c30rTod5_the_real_unrounded_old_end_directions_and_closed_switches_produce_the_actual_normalized_old_graph_on_the_same_compact_double_with_full_path_book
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

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Idx"=>Option I
local notation "Ω"=>(ℝ×ℝ)
local notation "V₂"=>EuclideanSpace ℝ (Fin 2)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "Iₙ"=>𝓘(ℝ,V₂)
local notation "Ang"=>C30RTod5SharpRimAngle Y
local notation "Nov"=>C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw"=>(Σ i:Idx,Ang i)
local notation "S₁"=>({(1:ℝ)}:Set ℝ)

/-- An actual solved old graph on the signed double of its original
cut. The normalized graph is read in the very atlas which writes
the unchanged physical core and each installed true terminal. -/
def C30RTod5TheActualOriginalParameterHasOneSolvedOldMaximalHeightAndWholeLiteralPathBookOnItsOwnPhysicalCut
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c:Idx→ℝ)(old:Bool×Q)(terminal:Aw)(q₀:Q):Prop :=
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  let K:=c30rTod5SameOriginalCut B.log c
  ∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (X:C30RTod5SamePhysicalCutRadius B.log c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (inK:q₀∈K),
    (∀i,StrictAnti (φ i) ∧ φ i (b i)=1) ∧
    W.model=P.producesIntrinsicCaps.writtenModel ∧
    (∀i,R.side i=Subtype.val ⁻¹' (B.log i).source) ∧
    (∀i,
      let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹
      let ε := c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)
      R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*ε/2 else ε)) ∧
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀q:K,(∀i,q.val∈(B.log i).source→(B.log i q.val).1<b i)→q∉R.baseClosed) ∧
    (∀q:K,q∉R.baseClosed→∀j p,q.val∈(extChartAt CutModel p).source→
      let x:=actualFillingDoubleIncl d j q
      let i:C30RTod5SignedFillIndex H Aw:=.inl (j,p)
      x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧
      ∀s:ℝ,Z.actualTensor 1 i (C.chart i x)=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (s,(extChartAt CutModel p) q.val))) ∧
    ∃ (j:D→C30RTod5SignedFillIndex H Aw)(J:∀x,x∈(C.chart (j x)).source),
      let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
      ∃ (F':C30RTod5ActualSameFillingSharpFamily A') (u:D→ᵇℝ),
        C30RTod5ActualNormalizedSharpZero F' (actualFillingDoubleIncl d true ⟨q₀,inK⟩) 1 u ∧
        (∀ x,A'.chart x=C.chart (j x)) ∧
        (∀ (q:K) (s:Bool),0<d q→j (actualFillingDoubleIncl d s q)=.inl (s,q.val)) ∧
        (∀ x y,F'.G 1 x y=Z.actualTensor 1 (j x) y) ∧
        ∃ D' : ActualFillingNativeADMAtlas A',
          (∀ x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F'.G 1 x y) ∧
          (∀ t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0) ∧
          (∀ x y,y∈(A'.chart x).target→∀ i:Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0) ∧
          (∀ t x y,y∈(A'.chart x).target→∃ L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            ∀ a b,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) a b=graphMinkowskiPair (L a) (L b)) ∧
          (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' (actualFillingDoubleIncl d true ⟨q₀,inK⟩) s) ∧
          C30RTod5WholeActualTwoWayFilledPathBook A' D' (actualFillingDoubleIncl d true ⟨q₀,inK⟩)

set_option maxHeartbeats 0 in
theorem c30rTod5_the_exact_original_asymptotic_and_inner_movement_on_one_installed_physical_roster_solve_the_old_maximal_equation_on_every_late_double_with_its_literal_timelike_paths
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (src:letI:=H.actualOrbitChartedSpace;(B.log none).source=eAF.source)
    (reader:letI:=H.actualOrbitChartedSpace;∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales Book B a L)
    (apart:letI:=H.actualOrbitChartedSpace;Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (κ:I→ℝ)(old:Bool×Q)(terminal:Aw)(y₀:ActualEndUnitSphere):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    letI:ChartedSpace V₂ (Ang none):=B.ch none
    let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
    ContMDiff Iₙ (𝓡 2) ∞ lift→ContMDiff (𝓡 2) Iₙ ∞ lift.symm→
    (∀i,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))→(∀i,Nonempty (Ang i))→(∀i,CompactSpace (Ang i))→
    ∀ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
      (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
      let kind:Idx→C30RTod5OriginalCapType:=fun i=>i.elim .asymptoticallyFlat (fun i=>if κ i=0 then .degenerate else .nondegenerate)
      let curv:Idx→ℝ:=fun i=>i.elim 0 κ
      (∀s y,G.Γ none s y=1 ∧ G.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) y ∧
        G.Yfield none s y=0 ∧ G.Wfield none s y=0)→
      (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
        G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
      C30RTod5NativeCofinalPhysicalCapsAreInstalled Book B a L N Qe G kind curv old terminal→
      (∀i:I,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests N Qe i
        (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i)))→
      ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
        let K₀:=c30rTod5SameOriginalCut B.log h
        let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
        let b (n:ℕ)(i:Idx):ℝ:=max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
        let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
        (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
        (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧
        ∀ᶠ n in atTop,
          C30RTod5TheActualOriginalParameterHasOneSolvedOldMaximalHeightAndWholeLiteralPathBookOnItsOwnPhysicalCut
            N Qe B L (b n) (c n) old terminal q₀:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI:ChartedSpace V₂ (Ang none):=B.ch none
  letI:Fintype Idx:=Fintype.ofFinite Idx
  intro lift lf li man ne cp X phase G kind curv out ins installed tested
  obtain ⟨R₀,af⟩:=
    c30rTod5_the_true_outer_log_head_supplies_its_actual_original_and_installed_unrotated_timelike_directions_in_all_receiving_angles
      N Qe k eAF r AF rp rad B src reader lf li
  let v:=max R₀ 1
  have vp:0<v:=zero_lt_one.trans_le (le_max_right _ _)
  let a₀:=max (a none) (max (B.base none) (Real.log v))+1
  have av:Real.log v<a₀:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have ab:B.base none<a₀:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have large:R₀<Real.exp a₀:=by
    calc
      R₀≤v:=le_max_left _ _
      _=Real.exp (Real.log v):=(Real.exp_log vp).symm
      _<Real.exp a₀:=Real.exp_lt_exp.mpr av
  let a':Idx→ℝ:=fun j=>j.elim a₀ (fun i=>a (some i))
  have farOld:∀s>a' none,∀y:Ang none,
      let curve (t:ℝ):M:=(N.product (t,(B.log none).symm (s,y))).val
      H.g (curve 0) (velocity curve 0) (velocity curve 0)<0:=by
    intro s hs y
    have st:(s,y)∈(B.log none).target:=by rw [B.target];exact ⟨ab.trans hs,mem_univ _⟩
    have rd:(B.log none) ((B.log none).symm (s,y))=(s,y):=(B.log none).right_inv st
    exact (af a₀ large).1 ((B.log none).symm (s,y)) ((B.log none).map_target st)
      (by rw [rd];exact hs.le)
  have widths(i:I):∃ K:Y i→Set (Y i),∃w>0,(∀y,∃j,y∈K j) ∧ (∀j,K j⊆(B.angle (some i) j).source) ∧
      ∀j,C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe B.log B.angle i j (κ i) w (X i) (K j):=
    (tested i).2 B.log B.angle rfl rfl
  choose innerRoom w wp cover inside applyInner using widths
  let room:∀i:Idx,Ang i→Set (Ang i)
    | none=>fun j=>(B.angle none j).source
    | some i=>innerRoom i
  have rc:∀i y,∃j,y∈room i j:=by
    intro i y
    cases i with
    | none=>exact ⟨y,B.angleCover none y⟩
    | some i=>exact cover i y
  have rs:∀i j,room i j⊆(B.angle i j).source:=by
    intro i j;cases i with
    | none=>exact Subset.rfl
    | some i=>exact inside i j
  obtain ⟨F,amp,wind,floor,fix,fs,field,tests,small⟩:=
    c30rTod5_the_actual_rim_phase_and_its_own_original_old_and_switch_widths_supply_a_single_early_head_with_all_later_physical_cut_bounds
      N B κ a' w wp X phase G (fun s y=>⟨(out s y).2.2.1,(out s y).2.2.2⟩)
      (fun i s y=>⟨(ins i s y).2.2.1,(ins i s y).2.2.2⟩)
      farOld (fun i=>(tested i).1)
  -- The outer head must dominate the separately prescribed harmonic
  -- comparison radius as well as the local cap travel widths.
  let floor' (i:Idx):ℝ:=max (floor i) a₀
  obtain ⟨n₀,z,zD,hFloor,Kc,qK,qSrc,head,calm,window,soon⟩:=
    c30rTod5_one_real_harmonic_head_and_one_original_compact_path_window_work_on_all_later_fills_of_that_same_end_book
      N N Book B a L domains k eAF r AF (fun q h=>(rad q h).1) src
      (fun q=>congrArg Prod.fst (reader q)) apart floor' y₀
  let b (n:ℕ)(i:Idx):ℝ:=max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
  let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
  let h:=c n₀
  let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  have hf:∀i,floor i<h i:=fun i=>((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hFloor i)
  have ha:a₀<h none:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hFloor none)
  have hb:∀i,B.base i<h i:=fun i=>(le_max_left _ _).trans_lt (hFloor i)
  refine ⟨h,z,zD,hb,Kc,qK,calm,?_⟩
  filter_upwards [soon] with n ⟨later,O,Oo,baseMem,qO,OSub,before,tube⟩
  have nc:∀i,h i<c n i:=by
    intro i
    have h':0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
    have b':b n i<c n i:=by dsimp only [c];linarith
    exact (later i).trans_lt b'
  let K:=c30rTod5SameOriginalCut B.log (c n)
  obtain ⟨φ,p,v,D,A,R,P,W,angle,ratio,band,openBand,calibrated,tag,sides,dom,rd,shape,seed,model,
    unchanged,body,solve⟩:=
    c30rTod5_every_actual_installed_late_cut_solves_its_old_maximal_section_with_the_same_phase_calibrated_radii_and_only_its_actual_two_physical_signs_with_full_path_book
      N Qe Book B a L G kind curv rfl old terminal installed apart F fix man ne cp fs room rc rs amp wind field h hb n
      z.val zD window calm qSrc head later O Oo OSub baseMem before tube qO
  have hOpen:∀i,R.hiOpen i=
      (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹*
      (if c30rTod5IsOriginalAFLabel i then 5*c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)/2
        else c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)):=by
    intro i
    exact (openBand i).trans (by rw [(shape i).2.2.2.1,(shape i).2.2.1])
  have aSwitch:∀i j x u,x∈R.physicalRoom (.switch ⟨i,j⟩ u)→
      R.lo i≤D.radius x.val.2.val→D.radius x.val.2.val≤R.hi i→
      h i≤(B.log i x.val.2.val).1→(B.log i x.val.2.val).2∈room i j→
      let C:=A.closedWrittenDoubleCover.repackNative L
      let y:=C.chart (.inr ⟨i,j⟩) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr ⟨i,j⟩) y) v v<0:=by
    intro i j x u sw lo hi dep own
    cases i with
    | none =>
      let g:=P.gapUnits none
      have γ:∀(j:Ang none) β,
          let dθ:Ω→L[ℝ]V₂:=mfderiv I₂ Iₙ ((B.angle none j).symm:Ω→Ang none) β
          P.γ ⟨none,j⟩ (1,β)=
            (c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) ((B.angle none j).symm β)).bilinearComp dθ dθ:=by
        intro j β J
        rw [(seed ⟨none,j⟩ (1,β)).2.1]
        change (G.γ none 1 ((B.angle none j).symm β)).bilinearComp J J=_
        rw [(out 1 ((B.angle none j).symm β)).2.1]
      have still:∀(j:Ang none) β,P.Y ⟨none,j⟩ (1,β)=0 ∧ P.W ⟨none,j⟩ (1,β)=0:=by
        intro j β
        have a₀':=(out 1 ((B.angle none j).symm β)).2.2
        rw [(seed ⟨none,j⟩ (1,β)).2.2.1,(seed ⟨none,j⟩ (1,β)).2.2.2]
        change (mfderiv Iₙ I₂ (B.angle none j) ((B.angle none j).symm β) (G.Yfield none 1 ((B.angle none j).symm β)):Ω)=0 ∧
          (mfderiv Iₙ I₂ (B.angle none j) ((B.angle none j).symm β) (G.Wfield none 1 ((B.angle none j).symm β)):Ω)=0
        rw [a₀'.1,a₀'.2]
        exact ⟨map_zero _,map_zero _⟩
      exact (af a₀ large).2 (c n) p φ D L A R W P dom rd model g (P.gapUnitsPos none)
        (by simpa only [c30rTod5IsOriginalAFLabel,if_true] using calibrated none)
        (by simpa only [(shape none).2.2.1,c30rTod5IsOriginalAFLabel,if_true] using (band none).1)
        (by simpa only [(shape none).2.2.1,c30rTod5IsOriginalAFLabel,if_true] using (band none).2)
        tag (shape none).1 (shape none).2.2.2.2 rfl
        (by simpa only [c30rTod5IsOriginalAFLabel] using (shape none).2.2.1)
        γ still old terminal u j x sw lo hi (ha.le.trans dep)
    | some i =>
      letI:ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      let j₀:Aw:=⟨some i,j⟩
      let eθ:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) j
      let g:=P.gapUnits (some i)
      have eps:P.scale (some i)=c30rTod5OriginalRatioScale false (c n (some i)):=(shape (some i)).2.2.1
      have angular:∀y∈eθ.source,
          let z:=eθ y
          let v:=mfderiv I₂ I₂ (eθ:Y i→Ω) y
          P.Γ j₀ (1,z)=(X i).Γ y ∧
          P.γ j₀ (1,z)=c30rTod5LiteralAngularGramWrittenIn (X i).γ eθ z ∧
          P.Y j₀ (1,z)=v ((X i).Y y) ∧ P.W j₀ (1,z)=v ((X i).W y):=by
        intro y ys z v
        have inv:eθ.symm z=y:=eθ.left_inv ys
        obtain ⟨g0,γ0,Y0,W0⟩:=seed j₀ (1,z)
        change P.Γ j₀ (1,z)=G.Γ (some i) 1 (eθ.symm z) at g0
        change P.γ j₀ (1,z)=c30rTod5LiteralAngularGramWrittenIn (G.γ (some i) 1) eθ z at γ0
        change P.Y j₀ (1,z)=mfderiv I₂ I₂ (eθ:Y i→Ω) (eθ.symm z) (G.Yfield (some i) 1 (eθ.symm z)) at Y0
        change P.W j₀ (1,z)=mfderiv I₂ I₂ (eθ:Y i→Ω) (eθ.symm z) (G.Wfield (some i) 1 (eθ.symm z)) at W0
        rw [inv] at g0 Y0 W0
        have gg:G.γ (some i) 1=(X i).γ:=funext (fun z=>(ins i 1 z).2.1)
        rw [gg] at γ0
        exact ⟨g0.trans (ins i 1 y).1,γ0,Y0.trans (congrArg v (ins i 1 y).2.2.1),
          W0.trans (congrArg v (ins i 1 y).2.2.2)⟩
      exact applyInner i j (c n) p φ D L A R W P dom rd model g (P.gapUnitsPos _) (small h (c n) hf nc i)
        (by simpa only [c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using calibrated (some i))
        (by simpa only [eps,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using (band (some i)).1)
        (by simpa only [eps,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using (band (some i)).2)
        (congrFun tag j₀) (shape (some i)).1 (shape (some i)).2.1 (shape (some i)).2.2.2.2 rfl eps
        angular old terminal u x own sw lo hi
  have hiOne(i:Idx):R.hi i<1:=by
    let a':=b n i+1/2
    have b':b n i<a':=by dsimp only [a'];linarith
    have c':a'+Real.log 8<c n i:=by dsimp only [a',c];linarith
    have tiny:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
      (c30rTod5IsOriginalAFLabel i) (b n i) a' (c n i) b' c'
    exact ((R.hiLtOpen i).trans_le (hOpen i).le).trans
      (tiny.2.2.2.2.2.2.2.2.1.trans tiny.2.2.2.2.2.2.2.2.2.1)
  have stays(q:K)(small:∀i,q.val∈(B.log i).source→(B.log i q.val).1<b n i):
      q∉R.baseClosed:=by
    have price(i:Idx)(hq:q.val∈(B.log i).source):D.radius q.val=1:=by
      have ph:1≤φ i ((B.log i q.val).1):=(angle i).2.2.2.1.ge.trans
        ((angle i).2.1.antitone (small i hq).le)
      rw [D.exactClippedRadius i q.val hq,min_eq_left (ph.trans (le_max_right _ _))]
    intro hq
    obtain ⟨i,hi,bad⟩:=mem_iUnion.mp hq
    have sr:q.val∈(B.log i).source:=by rw [sides i] at hi;exact hi
    change D.radius q.val≤R.hi i at bad
    rw [price i sr] at bad
    exact (hiOne i).not_ge bad
  obtain ⟨j,J,F',height,solved,charts,reads,g,adm,aMetric,aTime,aCross,aLor,aFamily,pathBook⟩:=solve (tests h hf) aSwitch
  exact ⟨φ,p,D,A,R,P,W,OSub qO,fun i=>⟨(angle i).2.1,(angle i).2.2.2.1⟩,funext model,sides,hOpen,stays,body,
    j,J,F',height,solved,charts,reads,g 1 (by simp),adm,aMetric,aTime,aCross,aLor,aFamily,pathBook⟩

end
end EMClassification.Tod4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem c30rTod5_actual_original_orbit_has_connected_stationary_base_for_its_complete_path_book
    (H:ClassificationInput (M:=M) (S:=S)) :
    IsPreconnected (univ:Set (OrbitSpace H.flow H.outside)) := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  obtain ⟨_,_,P,Ps,_,_,_⟩:=H.actualSmoothAffineProduct
  have su:Surjective (fun z:H.actualOutsideOpen=>(P z).2):=by
    intro q
    exact ⟨P.symm (0,q),congrArg Prod.snd (P.apply_symm_apply (0,q))⟩
  have h:=isPreconnected_univ.image (fun z:H.actualOutsideOpen=>(P z).2)
    (continuous_snd.comp Ps.continuous).continuousOn
  rw [image_univ,su.range_eq] at h
  exact h

set_option maxHeartbeats 0 in
/-- The original compact comparison problem at level one is not
supplied as external data. The original marked exterior chooses its
own four physical rims once, fits its original reference clock and
solves the maximal equation on every sufficiently late actual filled
double of that same synthetic extension of its own exterior. -/
theorem c30rTod5_the_bare_original_exterior_gets_both_the_solved_old_height_and_all_literal_two_way_physical_paths_on_every_late_actual_filling
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ):
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let Idx:=Option I
      let Ang:=C30RTod5SharpRimAngle Y
      ∃ fin:Finite I,
      letI:Finite I:=fin
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q Idx)
        (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)
        (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
        (κ:I→ℝ)(p₀:Bool×Q)(j₀:(Σ j:Idx,Ang j)),
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
          adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
          0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
        N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
          let K₀:=c30rTod5SameOriginalCut B.log h
          let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
          let b (n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
          let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
          (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
          (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧
          ∀ᶠ n in atTop,C30RTod5TheActualOriginalParameterHasOneSolvedOldMaximalHeightAndWholeLiteralPathBookOnItsOwnPhysicalCut
            N Qe B L (b n) (c n) p₀ j₀ q₀ := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J₀,pc,phys,strong,zero,matched⟩:=
    c30rTod5_the_bare_original_exterior_pays_one_complete_actual_matched_roster_whose_four_models_keep_their_true_angular_actions H core z₀ τ
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI cp(i:I):CompactSpace (Y i):=by
    obtain ⟨x,hx⟩:=i.property
    exact isCompact_iff_compactSpace.mp (hx ▸ (parts.2.1 x).2.1)
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  letI(i:I):PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (conn i).isPreconnected
  letI(i:I):SecondCountableTopology (Y i):=by
    letI:ChartedSpace (ℝ×ℝ) (Y i):=(U i).charted
    exact ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=Y i)
  let Ω:Type:=(ℝ×ℝ)
  let y₀:ActualEndUnitSphere:=⟨‖z₀.val‖⁻¹ • z₀.val,by
    have n:0<‖z₀.val‖:=(H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans z₀.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']⟩
  let p₀:Bool×OrbitSpace H.flow H.outside:=(false,H.actualTailQuotient z₀)
  let j₀:(Σ j:Idx,Ang j):=⟨none,ULift.up y₀⟩
  let Witness (i:I)(ch:ChartedSpace Ω (Y i))(N:RestActualOriginalPhysicalEndReceipt H τ)(l κ:ℝ):
      letI:=ch
      ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i),C30RTod5ActualCommonCapAngularPhase X→
        (Y i→OpenPartialHomeomorph (Y i) Ω)→Prop :=
    letI:=ch
    fun X phase θ=>C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i (U i).chart l κ X phase θ
  have chooseExact(i:I)(N:RestActualOriginalPhysicalEndReceipt H τ)(l:ℝ)(late:(U i).cut≤l)
      (read:∀s>l,∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y):=
    c30rTod5_every_physical_rim_of_this_one_matched_clock_chooses_its_actual_old_travel_cap_in_the_same_receiving_angles
      adm N Qe R P i (D i) (e i) (U i) (J₀ i) (pc i) (strong i) l late read
  obtain ⟨C,N,T,eAF,k,r,B,a,L,κ,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,polar,logs,zeroN,rooms,man,dom,
    X,phase,G,tests,out,ins,installed⟩:=
    c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_and_uses_its_own_actual_harmonic_zero_section_with_the_same_actual_comparison_atlases
      adm U J₀ zero matched Witness chooseExact Qe p₀ j₀ (ULift.up y₀) (c30rTod5_actual_original_orbit_has_connected_stationary_base_for_its_complete_path_book H)
  have apart:Pairwise (Disjoint on (fun i:Idx=>(B.log i).source)):=by
    intro i j hij
    change Disjoint (B.log i).source (B.log j).source
    rw [←rooms i,←rooms j]
    exact C.separate i j hij
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  letI(i:Idx):Nonempty (Ang i):=by
    cases i with
    | none=>exact ⟨ULift.up y₀⟩
    | some i=>exact nonempty_subtype.mpr (conn i).nonempty
  letI(i:Idx):CompactSpace (Ang i):=by cases i <;> infer_instance
  have owns(i:I):C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
      (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i)):=by
    rw [(logs i).1]
    exact tests i
  have oldSolved:=c30rTod5_the_exact_original_asymptotic_and_inner_movement_on_one_installed_physical_roster_solve_the_old_maximal_equation_on_every_late_double_with_its_literal_timelike_paths
    N Qe C B a L k eAF r rp AF rad src rd dom apart κ p₀ j₀ y₀
    polar.1 polar.2 man (fun _=>inferInstance) (fun _=>inferInstance)
    X phase G out ins installed owns
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,inferInstance,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,rooms,dom,oldSolved⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_bare_original_exterior_gets_both_the_solved_old_height_and_all_literal_two_way_physical_paths_on_every_late_actual_filling
