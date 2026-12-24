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
theorem c30rTod5_the_whole_actual_band_direction_follows_from_its_real_old_and_switch_signs_and_the_same_exact_cap_angular_phase
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Q₀:ActualNormalizedErnstPotentials H}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R S₀)
    (P:C30RTod5OriginalAngularCapSeed R S₀)
    (old:Bool×C30RBase H)(terminal:T)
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
      Z.actualTensor 1 (.inr j) (C.chart (.inr j) (G w))=
        P.producesIntrinsicCaps.writtenModel j 1 (C.chart (.inr j) (G w))) →
    (∀p,(G w)∈R.physicalRoom (.original p)→
      actualFillingPair4 (Z.actualTensor 1 (.inl p) (C.chart (.inl p) (G w))) (u (.inl p)) (u (.inl p))<0) →
    (d (G w).val.2≤R.hi i→∃ (j:T)(θ:OpenPartialHomeomorph Y Ω)(B:Opens (ℝ×Y))
      (ξ:ℝ→ℝ)(ang k:ℝ),
      R.label j=i ∧ w∈B ∧ w.2∈θ.source ∧
      ContMDiffOn J CutModel ∞ G B ∧ ContDiff ℝ ∞ ξ ∧
      ContMDiffOn AY 𝓘(ℝ,Ω) ∞ θ θ.source ∧
      (∀q∈B,q.2∈θ.source→G q∈(C.chart (.inr j)).source ∧
        C.chart (.inr j) (G q)=L (ξ q.1,θ q.2)) ∧
      let a:=mfderiv AY 𝓘(ℝ,Ω) θ w.2 Y₀
      m w.1=c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i) (P.gapUnits i) ang k (ξ w.1) ∧
      P.Y j (1,θ w.2)=ang • a ∧ P.W j (1,θ w.2)=k • a ∧
      ∀p,(G w)∈R.physicalRoom (.switch j p)→R.lo i≤d (G w).val.2→
        let y:=C.chart (.inr j) (G w)
        let U:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift j (1,y)))
        actualFillingPair4 (Z.actualTensor 1 (.inr j) y) U U<0) →
    ∃ j,G w∈(C.chart j).source ∧
      actualFillingPair4 (Z.actualTensor 1 j (C.chart j (G w))) (u j) (u j)<0:=by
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
    j 1 W.one y yt a ang k (by rw [lay];exact YY) (by rw [lay];exact WW)
  dsimp only at phys
  rw [←m'] at phys
  have vv:u (.inr j)=actualAxisRepack.symm (1,L (0,-E.drift j (1,y))):=by
    rw [uv,phys.1,neg_smul] <;> rfl
  refine ⟨.inr j,src,?_⟩
  change actualFillingPair4 (Z.actualTensor 1 (.inr j) y) (u (.inr j)) (u (.inr j))<0
  have cases:=signs.2 j jl src
  by_cases low:d (G w).val.2<R.lo i
  · have g:=cap j (cases.1 low)
    rw [g,uv]
    exact phys.2.1.trans_lt (neg_lt_zero.mpr (E.physical j (1,y) ⟨W.one,yt⟩).1)
  · have l:R.lo i≤d (G w).val.2:=le_of_not_gt low
    obtain ⟨p,pp⟩:=cases.2 l deep
    rw [vv]
    exact sw p pp l
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_actual_band_direction_follows_from_its_real_old_and_switch_signs_and_the_same_exact_cap_angular_phase
