import C30RTod5TheFixedOriginalLongBandHasItsExactOpenTerminalWriterInEveryGenuineChosenReceivingAngleR4
import C30RTod5TheSameRetainedPhysicalCorotatingBandVelocityStaysTimelikeInItsActualFillingThroughoutTheClosedCanonicalDeformation
import C30RTod5TheLiteralPhysicalRadiusSelectsTheUnmodifiedRoomOrTheSameChosenNativeCapAndTrueTransitionOnBothPages
import C30RTod5TheSameSignedPhysicalBandWritesItsOwnMovingAngularTangentAndTrueCapPhaseR3
import C30RTod5TheSamePhysicalFillingWithHeterogeneousNativeEndAnglesConsumesItsFixedOriginalTwoPagePathBookAndProducesTheOldMaximalGraph

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S T I V Y:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I][NormedAddCommGroup V][NormedSpace ℝ V][TopologicalSpace Y][ChartedSpace V Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {K:Set (C30RBase H)}{d:K→ℝ}
  {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T (ℝ×ℝ)}
  {L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}

local notation "Ω" => (ℝ×ℝ)
local notation "AY" => 𝓘(ℝ,V)
local notation "J" => (RModel.prod AY)
local notation "D" => (ActualFillingDouble d)

private theorem c30rTod5_the_heterogeneous_physical_band_keeps_its_native_angular_derivative_with_no_radial_column
    {B Y V:Type*}[TopologicalSpace B][ChartedSpace SpaceModel B][IsManifold CutModel ∞ B]
    [TopologicalSpace Y][NormedAddCommGroup V][NormedSpace ℝ V][ChartedSpace V Y][IsManifold 𝓘(ℝ,V) ∞ Y]
    (e : OpenPartialHomeomorph B SpaceModel)
    (eA : e∈IsManifold.maximalAtlas CutModel ∞ B)
    (θ : OpenPartialHomeomorph Y Ω)
    (θS : ContMDiffOn (𝓘(ℝ,V)) (𝓘(ℝ,Ω)) ∞ θ θ.source)
    (G : ℝ×Y→B) (U : Opens (ℝ×Y))
    (GS : ContMDiffOn (RModel.prod (𝓘(ℝ,V))) CutModel ∞ G U)
    (ξ : ℝ→ℝ) (ξS : ContDiff ℝ ∞ ξ) (L : (ℝ×Ω)≃L[ℝ]SpaceModel)
    (read : ∀ q∈U, q.2∈θ.source→
      G q∈e.source ∧ e (G q)=L (ξ q.1,θ q.2))
    (z : ℝ×Y) (Z : z∈U) (Zθ : z.2∈θ.source) (a : V) :
    mfderiv CutModel CutModel e (G z) (mfderiv (RModel.prod (𝓘(ℝ,V))) CutModel G z (0,a))=
      L (0,mfderiv (𝓘(ℝ,V)) (𝓘(ℝ,Ω)) θ z.2 a) := by
  have Gd := (GS.contMDiffAt (U.isOpen.mem_nhds Z)).mdifferentiableAt (by simp)
  have ed := (contMDiffAt_of_mem_maximalAtlas eA (read z Z Zθ).1).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z ed Gd ((0:ℝ),a)
  change mfderiv (RModel.prod (𝓘(ℝ,V))) (𝓘(ℝ,SpaceModel)) (e∘G) z (0,a)=_ at hd
  have germ : (e∘G : ℝ×Y→SpaceModel)=ᶠ[𝓝 z]
      (fun q=>L (ξ q.1,θ q.2)) := by
    filter_upwards [U.isOpen.mem_nhds Z,(θ.open_source.preimage continuous_snd).mem_nhds Zθ] with q Q H
    exact (read q Q H).2
  rw [germ.mfderiv_eq (I:=RModel.prod (𝓘(ℝ,V))) (I':=𝓘(ℝ,SpaceModel))] at hd
  let ProdI := RModel.prod (𝓘(ℝ,V))
  have fstD : HasMFDerivAt ProdI RModel (fun q : ℝ×Y=>q.1) z (ContinuousLinearMap.fst ℝ ℝ V) :=
    hasMFDerivAt_fst z
  have sndD : HasMFDerivAt ProdI (𝓘(ℝ,V)) (fun q : ℝ×Y=>q.2) z (ContinuousLinearMap.snd ℝ ℝ V) :=
    hasMFDerivAt_snd z
  have xa : MDifferentiableAt RModel RModel ξ z.1 :=
    (contMDiff_iff_contDiff.mpr ξS).contMDiffAt.mdifferentiableAt (by simp)
  have yt : MDifferentiableAt (𝓘(ℝ,V)) (𝓘(ℝ,Ω)) θ z.2 :=
    (θS.contMDiffAt (θ.open_source.mem_nhds Zθ)).mdifferentiableAt (by simp)
  let M₁ := mfderiv RModel RModel ξ z.1
  let M₂ := mfderiv (𝓘(ℝ,V)) (𝓘(ℝ,Ω)) θ z.2
  have fp : HasMFDerivAt ProdI (RModel.prod (𝓘(ℝ,Ω))) (fun q : ℝ×Y=>(ξ q.1,θ q.2)) z
      ((M₁.comp (ContinuousLinearMap.fst ℝ ℝ V)).prod (M₂.comp (ContinuousLinearMap.snd ℝ ℝ V))) :=
    (xa.hasMFDerivAt.comp z fstD).prodMk (yt.hasMFDerivAt.comp z sndD)
  have Le : HasMFDerivAt (RModel.prod (𝓘(ℝ,Ω))) (𝓘(ℝ,SpaceModel))
      L (ξ z.1,θ z.2) (L : (ℝ×Ω)→L[ℝ]SpaceModel) := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have C := (Le.comp z fp).mfderiv
  have C' := DFunLike.congr_fun C ((0:ℝ),a)
  change mfderiv ProdI CutModel (fun q : ℝ×Y=>L (ξ q.1,θ q.2)) z (0,a)=L (M₁ 0,M₂ a) at C'
  rw [map_zero] at C'
  exact hd.symm.trans C'

variable [IsManifold (𝓘(ℝ,V)) ∞ Y]


/-- This is a payoff on the actual filled metric. The selected
original room or angular receiving room stays fixed across the
determining radius test. The cap case needs no perturbation or
a third timelike hypothesis; the two true speed coefficients
give its literal negative lapse square. -/
theorem c30rTod5_the_whole_actual_band_direction_joins_its_real_old_and_switch_signs_in_the_same_signed_cap_at_every_installed_parameter
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Q₀:ActualNormalizedErnstPotentials H}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R S₀)
    (P:C30RTod5OriginalAngularCapSeed R S₀)
    (old:Bool×C30RBase H)(terminal:T)(s:ℝ)(hs:s∈S₀)
    (G:ℝ×Y→D)(F:StationaryFlow Y)(m:ℝ→ℝ)(w:ℝ×Y)(i:I)
    (side:(G w).val.2∈R.side i):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let Y₀:V:=mfderiv RModel AY (fun t:ℝ=>F.eval t w.2) 0 (1:ℝ)
    let v:SpaceModel:=(-m w.1) • mfderiv J CutModel G w (0,Y₀)
    let u(j:C30RTod5SignedFillIndex H T):SpaceTimeModel:=
      actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart j) (G w) v)
    (∀j,(G w)∈R.physicalRoom (.cap j)→
      Z.actualTensor s (.inr j) (C.chart (.inr j) (G w))=
        P.producesIntrinsicCaps.writtenModel j s (C.chart (.inr j) (G w))) →
    (∀p,(G w)∈R.physicalRoom (.original p)→
      actualFillingPair4 (Z.actualTensor s (.inl p) (C.chart (.inl p) (G w))) (u (.inl p)) (u (.inl p))<0) →
    (d (G w).val.2≤R.hi i→∃ (j:T)(θ:OpenPartialHomeomorph Y Ω)(B:Opens (ℝ×Y))
      (ξ:ℝ→ℝ)(ang k:ℝ),
      R.label j=i ∧ w∈B ∧ w.2∈θ.source ∧
      ContMDiffOn J CutModel ∞ G B ∧ ContDiff ℝ ∞ ξ ∧
      ContMDiffOn AY 𝓘(ℝ,Ω) ∞ θ θ.source ∧
      (∀q∈B,q.2∈θ.source→G q∈(C.chart (.inr j)).source ∧
        C.chart (.inr j) (G q)=L (ξ q.1,θ q.2)) ∧
      let a:=mfderiv AY 𝓘(ℝ,Ω) θ w.2 Y₀
      m w.1=c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i) (P.gapUnits i) ang k (ξ w.1) ∧
      P.Y j (s,θ w.2)=ang • a ∧ P.W j (s,θ w.2)=k • a ∧
      ∀p,(G w)∈R.physicalRoom (.switch j p)→R.lo i≤d (G w).val.2→
        let y:=C.chart (.inr j) (G w)
        let U:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift j (s,y)))
        actualFillingPair4 (Z.actualTensor s (.inr j) y) U U<0) →
    ∃ j,G w∈(C.chart j).source ∧
      actualFillingPair4 (Z.actualTensor s j (C.chart j (G w))) (u j) (u j)<0:=by
  classical
  intro C cs Z Y₀ v u cap oldSign near
  letI:ChartedSpace SpaceModel D:=cs
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  have signs:=R.the_actual_signed_distance_chooses_both_true_cutoff_endpoints_in_the_same_native_terminal_room (G w) i side
  by_cases past:R.hi i<d (G w).val.2
  · obtain ⟨p,pp⟩:=signs.1 past
    exact ⟨.inl p,pp.1,oldSign p pp⟩
  have deep:d (G w).val.2≤R.hi i:=le_of_not_gt past
  obtain ⟨j,θ,B,ξ,ang,k,jl,wB,wθ,GS,ξS,θS,read,ms,YY,WW,sw⟩:=near deep
  let e:=C.chart (.inr j)
  let y:=e (G w)
  let a:=mfderiv AY 𝓘(ℝ,Ω) θ w.2 Y₀
  let E:=P.producesIntrinsicCaps
  have src:G w∈e.source:=(read w wB wθ).1
  have yt:y∈e.target:=e.map_source src
  have lay:L.symm y=(ξ w.1,θ w.2):=congrArg L.symm ((read w wB wθ).2) |>.trans (L.symm_apply_apply _)
  have maj:e∈IsManifold.maximalAtlas CutModel ∞ D:=IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨.inr j,rfl⟩
  have vel:=c30rTod5_the_heterogeneous_physical_band_keeps_its_native_angular_derivative_with_no_radial_column
    e maj θ θS G B GS ξ ξS L read w wB wθ Y₀
  have uv:u (.inr j)=actualAxisRepack.symm (1,L (0,(-m w.1) • a)):=by
    change actualAxisRepack.symm (1,mfderiv CutModel CutModel e (G w)
      ((-m w.1) • mfderiv J CutModel G w (0,Y₀)))=_
    rw [map_smul,vel]
    have E':(-m w.1) • L ((0:ℝ),a)=L (0,(-m w.1) • a):=
      ((L:(ℝ×Ω)→L[ℝ]SpaceModel).map_smul (-m w.1) ((0:ℝ),a)).symm.trans
        (congrArg (fun t:ℝ×Ω=>L t) (Prod.ext (smul_zero _) rfl))
    exact congrArg (fun z:SpaceModel=>actualAxisRepack.symm ((1:ℝ),z)) E'
  have m':m w.1=c30rTod5TrueCapPhaseSpeed (P.kind (R.label j)) (P.timeUnits (R.label j))
      (P.scale (R.label j)) (P.gapUnits (R.label j)) ang k (L.symm y).1:=by rw [jl,lay];exact ms
  have phys:=P.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions
    j s hs y yt a ang k (by rw [lay];exact YY) (by rw [lay];exact WW)
  dsimp only at phys
  rw [←m'] at phys
  have vv:u (.inr j)=actualAxisRepack.symm (1,L (0,-E.drift j (s,y))):=by
    rw [uv,phys.1,neg_smul] <;> rfl
  refine ⟨.inr j,src,?_⟩
  change actualFillingPair4 (Z.actualTensor s (.inr j) y) (u (.inr j)) (u (.inr j))<0
  have cases:=signs.2 j jl src
  by_cases low:d (G w).val.2<R.lo i
  · have g:=cap j (cases.1 low)
    rw [g,uv]
    exact phys.2.1.trans_lt (neg_lt_zero.mpr (E.physical j (s,y) ⟨hs,yt⟩).1)
  · have l:R.lo i≤d (G w).val.2:=le_of_not_gt low
    obtain ⟨p,pp⟩:=cases.2 l deep
    rw [vv]
    exact sw p pp l
end
end EMClassification.Tod4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {Y V:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)]
  [∀i,NormedSpace ℝ (V i)][∀i,ChartedSpace (V i) (Y i)][∀i,IsManifold 𝓘(ℝ,V i) ∞ (Y i)]
variable {K:Set (C30RBase H)}{d:K→ℝ}{J:I→Type*}
local notation "Ω" => (ℝ×ℝ)
local notation "DF" => (ActualFillingDouble d)
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) (Σ i,J i) Ω}
  {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}

/-- Shortening the real long band to its open terminal subroom
is only a restriction of one physical map. The signed radial speed
there is the unclipped physical coordinate; no derivative of "min"
on the retained original pages enters the path direction. -/
theorem c30rTod5_the_same_true_long_signed_band_at_each_physical_parameter_pays_its_exact_angular_time_direction_from_the_actual_switch_and_unchanged_flight
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (P:C30RTod5OriginalAngularCapSeed R S₀)
    (old:Bool×C30RBase H)(terminal:Σ i,J i)(s:ℝ)(hs:s∈S₀)(physical:s∈Icc (0:ℝ) 1)
    (gap:∀ x∈H.outside,c30rOriginalF H x<1)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(a b₀ b c h:I→ℝ)
    (earlier:∀i,a i<b₀ i)(target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (price:∀i,StrictAnti (φ i) ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i))
    (Lr:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i))
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (smallRoom:∀i,J i→Set (Y i))(θcov:∀i y,∃j,y∈smallRoom i j)
    (θin:∀i j,smallRoom i j⊆(θ i j).source)
    (θsmooth:∀i j,ContMDiffOn 𝓘(ℝ,V i) 𝓘(ℝ,Ω) ∞ (θ i j) (θ i j).source)
    (src:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (rd:∀j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val)
    (labels:R.label=Sigma.fst)(sides:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
    (small:∀i,R.hi i<1)
    (G:∀i,ℝ×Y i→DF)(O:∀i,Opens (ℝ×Y i))
    (read:∀i z,z∈O i→
      let u:=(Lr i).ψ (h i)*(1-2*z.1)
      |u|<1 ∧ (G i z).val.2.val=(e i).symm ((Lr i).extended.symm |u|,z.2) ∧
      (G i z).val.1=(if 0≤u then 1 else -1)*min 1 ((Lr i).factor*|u|))
    (F:∀i,StationaryFlow (Y i))
    (FS:∀i,ContMDiff (RModel.prod 𝓘(ℝ,V i)) 𝓘(ℝ,V i) ∞ (fun z:ℝ×Y i=>(F i).eval z.1 z.2))
    (amp k:I→ℝ):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel DF:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let ξ: I→ℝ→ℝ := fun i v=>(Lr i).factor*((Lr i).ψ (h i)*(1-2*v))
    let dep: I→ℝ→ℝ := fun i v=>(Lr i).extended.symm |(Lr i).ψ (h i)*(1-2*v)|
    let m:I→ℝ→ℝ:=fun i v=>c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i)
      (P.gapUnits i) (amp i) (k i) (ξ i v)
    (∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,V i)) CutModel ∞ (G i) (O i)) →
    (∀j x,x∈R.physicalRoom (.cap j)→
      Z.actualTensor s (.inr j) (C.chart (.inr j) x)=P.producesIntrinsicCaps.writtenModel j s (C.chart (.inr j) x)) →
    (∀ i j y,y∈(θ i j).source→
      let Dθ:=mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) y
      let v:=mfderiv RModel 𝓘(ℝ,V i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
      P.Y ⟨i,j⟩ (s,θ i j y)=amp i • Dθ v ∧ P.W ⟨i,j⟩ (s,θ i j y)=k i • Dθ v) →
    (∀i w,w∈O i→w.1∈Icc (0:ℝ) 1→∀ p₀,(G i w)∈R.physicalRoom (.original p₀)→
      let curve:ℝ→M:=fun t=>(N.product (t,(e i).symm (dep i w.1,(F i).eval (-(m i w.1)*t) w.2))).val
      H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) →
    (∀i j w,w∈O i→w.1∈Icc (0:ℝ) 1→w.2∈smallRoom i j→
      ∀p₀,(G i w)∈R.physicalRoom (.switch ⟨i,j⟩ p₀)→R.lo i≤d (G i w).val.2→
        let y:=C.chart (.inr ⟨i,j⟩) (G i w)
        let U:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (s,y)))
        actualFillingPair4 (Z.actualTensor s (.inr ⟨i,j⟩) y) U U<0) →
    (∀i,ContDiff ℝ ∞ (m i)) ∧
    ∀ i w,w∈O i→w.1∈Icc (0:ℝ) 1→
      ∃ j,G i w∈(C.chart j).source ∧
        let Y₀:=mfderiv RModel 𝓘(ℝ,V i) (fun t:ℝ=>(F i).eval t w.2) 0 (1:ℝ)
        let v:=(-m i w.1) • mfderiv (RModel.prod 𝓘(ℝ,V i)) CutModel (G i) w (0,Y₀)
        let u:=actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart j) (G i w) v)
        actualFillingPair4 (Z.actualTensor s j (C.chart j (G i w))) u u<0:=by
  classical
  intro C cs Z ξ dep m GS cap field original sw
  letI:ChartedSpace SpaceModel DF:=cs
  letI:IsManifold CutModel ∞ DF:=C.sameDoubleIsManifold d
  obtain ⟨ξS,eR,write⟩:=c30rTod5_the_genuine_long_original_band_keeps_its_true_unclipped_radius_and_angular_derivative_on_every_actual_terminal_open_germ
    e a b₀ b c h earlier target φ p price Lr θ K d A L src rd G O read
  refine ⟨fun i=>?_,?_⟩
  · exact ((c30rTod5_true_cap_phase_speed_is_smooth_and_unchanged_by_exchange_of_the_actual_copies
      (P.kind i) (P.timeUnits i) (P.scale i) (P.gapUnits i) (amp i) (k i) (P.scalePos i)).1.comp (ξS i))
  intro i w wi wb
  have side:(G i w).val.2∈R.side i:=by rw [sides i];exact (eR i w wi).1
  have gd:MDifferentiableAt (RModel.prod 𝓘(ℝ,V i)) CutModel (G i) w:=
    ((GS i).contMDiffAt ((O i).isOpen.mem_nhds wi)).mdifferentiableAt (by simp)
  have pd:MDifferentiableAt RModel 𝓘(ℝ,V i) (fun t:ℝ=>(F i).eval t w.2) 0:=
    ((FS i).comp ((contMDiff_id : ContMDiff RModel RModel ∞ (id:ℝ→ℝ)).prodMk
      (contMDiff_const : ContMDiff RModel 𝓘(ℝ,V i) ∞ fun _:ℝ=>w.2))).contMDiffAt.mdifferentiableAt (by simp)
  apply c30rTod5_the_whole_actual_band_direction_joins_its_real_old_and_switch_signs_in_the_same_signed_cap_at_every_installed_parameter
    W P old terminal s hs (G i) (F i) (m i) w i side (fun j hj=>cap j (G i w) hj)
  · intro oldChart oldRoom
    exact c30rTod5_the_actual_retained_corotating_curve_pays_its_time_one_path_velocity_in_the_same_physical_filling_at_every_actual_parameter
      W old terminal s hs physical gap (G i) (F i) (m i w.1) w pd (e i) (dep i) (O i) wi
      (fun q hq=>(read i q hq).2.1) oldChart oldRoom gd (original i w wi wb oldChart oldRoom)
  intro hd
  obtain ⟨j,jSmall⟩:=θcov i w.2
  have jy:w.2∈(θ i j).source:=θin i j jSmall
  let room : Opens (ℝ×Y i):=⟨{z∈O i | |ξ i z.1|<1},
    (O i).isOpen.inter (isOpen_Iio.preimage (((ξS i).continuous.comp continuous_fst).abs))⟩
  have hg:|(G i w).val.1|=d (G i w).val.2:=
    actualFillingDouble_abs_coordinate d A.dnonneg (G i w)
  have d1:|(G i w).val.1|<1:=by rw [hg];exact hd.trans_lt (small i)
  have wd:|ξ i w.1|<1:=by
    obtain ⟨_,_,hw⟩:=read i w wi
    let u:ℝ:=(Lr i).ψ (h i)*(1-2*w.1)
    change (G i w).val.1=(if 0≤u then (1:ℝ) else -1)*min 1 ((Lr i).factor*|u|) at hw
    have v:0≤min 1 ((Lr i).factor*|u|):=le_min zero_le_one (mul_nonneg (Lr i).positiveFactor.le (abs_nonneg _))
    rw [hw,abs_mul,abs_of_nonneg v] at d1
    have ab:|(if 0≤u then (1:ℝ) else -1)|=1:=by split <;> norm_num
    rw [ab,one_mul] at d1
    change |(Lr i).factor*u|<1
    rw [abs_mul,abs_of_pos (Lr i).positiveFactor]
    by_contra! bad
    rw [min_eq_left bad] at d1
    exact (lt_irrefl _ d1)
  have lab:R.label ⟨i,j⟩=i:=by rw [labels]
  obtain ⟨Yeq,Weq⟩:=field i j w.2 jy
  exact ⟨⟨i,j⟩,θ i j,room,ξ i,amp i,k i,lab,⟨wi,wd⟩,jy,
    (GS i).mono (fun _ z=>z.1),ξS i,θsmooth i j,
    (fun q Xq Yq=>write i j q Xq.1 Xq.2 Yq),rfl,Yeq,Weq,
    (fun p₀ hp lp=>sw i j w wi wb jSmall p₀ hp lp)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_actual_band_direction_joins_its_real_old_and_switch_signs_in_the_same_signed_cap_at_every_installed_parameter
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_long_signed_band_at_each_physical_parameter_pays_its_exact_angular_time_direction_from_the_actual_switch_and_unchanged_flight
