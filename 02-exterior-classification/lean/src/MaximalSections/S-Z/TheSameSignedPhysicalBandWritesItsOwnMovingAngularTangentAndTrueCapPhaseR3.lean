import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3
import C30RTod5TheActualPhysicalFillingBandsRunBetweenTwoIdenticalRetainedRimsAndCoverTheWholeComplementR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B Y E : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold (𝓘(ℝ,E)) ∞ Y]

/-- The tangent of the actual open signed material band, not just
the tangent of the angular chart in isolation. No derivative of
the signed radial coordinate is introduced by this angular leg. -/
theorem c30rTod5_the_true_signed_band_transports_its_own_angular_velocity_without_a_radial_column
    (e : OpenPartialHomeomorph B SpaceModel)
    (eA : e∈IsManifold.maximalAtlas CutModel ∞ B)
    (θ : OpenPartialHomeomorph Y E)
    (θS : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ θ θ.source)
    (G : ℝ×Y→B) (U : Opens (ℝ×Y))
    (GS : ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ G U)
    (ξ : ℝ→ℝ) (ξS : ContDiff ℝ ∞ ξ) (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (read : ∀ q∈U, q.2∈θ.source→
      G q∈e.source ∧ e (G q)=L (ξ q.1,θ q.2))
    (z : ℝ×Y) (Z : z∈U) (Zθ : z.2∈θ.source) (a : E) :
    mfderiv CutModel CutModel e (G z) (mfderiv (RModel.prod (𝓘(ℝ,E))) CutModel G z (0,a))=
      L (0,mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) θ z.2 a) := by
  have Gd := (GS.contMDiffAt (U.isOpen.mem_nhds Z)).mdifferentiableAt (by simp)
  have ed := (contMDiffAt_of_mem_maximalAtlas eA (read z Z Zθ).1).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z ed Gd ((0:ℝ),a)
  change mfderiv (RModel.prod (𝓘(ℝ,E))) (𝓘(ℝ,SpaceModel)) (e∘G) z (0,a)=_ at hd
  have germ : (e∘G : ℝ×Y→SpaceModel)=ᶠ[𝓝 z]
      (fun q=>L (ξ q.1,θ q.2)) := by
    filter_upwards [U.isOpen.mem_nhds Z,(θ.open_source.preimage continuous_snd).mem_nhds Zθ] with q Q H
    exact (read q Q H).2
  rw [germ.mfderiv_eq (I:=RModel.prod (𝓘(ℝ,E))) (I':=𝓘(ℝ,SpaceModel))] at hd
  let J := RModel.prod (𝓘(ℝ,E))
  have fstD : HasMFDerivAt J RModel (fun q : ℝ×Y=>q.1) z (ContinuousLinearMap.fst ℝ ℝ E) :=
    hasMFDerivAt_fst z
  have sndD : HasMFDerivAt J (𝓘(ℝ,E)) (fun q : ℝ×Y=>q.2) z (ContinuousLinearMap.snd ℝ ℝ E) :=
    hasMFDerivAt_snd z
  have xa : MDifferentiableAt RModel RModel ξ z.1 :=
    (contMDiff_iff_contDiff.mpr ξS).contMDiffAt.mdifferentiableAt (by simp)
  have yt : MDifferentiableAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) θ z.2 :=
    (θS.contMDiffAt (θ.open_source.mem_nhds Zθ)).mdifferentiableAt (by simp)
  let M₁ := mfderiv RModel RModel ξ z.1
  let M₂ := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) θ z.2
  have fp : HasMFDerivAt J (RModel.prod (𝓘(ℝ,E))) (fun q : ℝ×Y=>(ξ q.1,θ q.2)) z
      ((M₁.comp (ContinuousLinearMap.fst ℝ ℝ E)).prod (M₂.comp (ContinuousLinearMap.snd ℝ ℝ E))) :=
    (xa.hasMFDerivAt.comp z fstD).prodMk (yt.hasMFDerivAt.comp z sndD)
  have Le : HasMFDerivAt (RModel.prod (𝓘(ℝ,E))) (𝓘(ℝ,SpaceModel))
      L (ξ z.1,θ z.2) (L : (ℝ×E)→L[ℝ]SpaceModel) := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have C := (Le.comp z fp).mfderiv
  have C' := DFunLike.congr_fun C ((0:ℝ),a)
  change mfderiv J CutModel (fun q : ℝ×Y=>L (ξ q.1,θ q.2)) z (0,a)=L (M₁ 0,M₂ a) at C'
  rw [map_zero] at C'
  exact hd.symm.trans C'

section ActualCap

variable {M U T I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} [Fintype I] {K : Set (C30RBase H)} {d : K→ℝ}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S : Set ℝ}

/-- For the actual unmodified material band and its original angular
action, the physical graph direction encoded by that circle flow is
the model's exactly timelike corotating direction. This is a computation
of its true tangent in the same fitted terminal chart. Neither the
radial differential nor the stationary clock is replaced by a plateau. -/
theorem c30rTod5_the_actual_native_material_band_realizes_its_own_generated_corotating_cap_direction
    (B₀ : C30RTod5OriginalAngularCapSeed R S)
    (j : T) (s : ℝ) (sS : s∈S)
    (θ : OpenPartialHomeomorph Y E)
    (θS : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ θ θ.source)
    (G : ℝ×Y→ActualFillingDouble d) (U : Opens (ℝ×Y))
    (ξ : ℝ→ℝ) (ξS : ContDiff ℝ ∞ ξ)
    (P : StationaryFlow Y) (z : ℝ×Y) (Z : z∈U) (Zθ : z.2∈θ.source)
    (Ω k : ℝ) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    let e := C.chart (.inr j)
    let J := RModel.prod (𝓘(ℝ,E))
    let B := B₀.producesIntrinsicCaps
    let a : E := mfderiv RModel (𝓘(ℝ,E)) (fun t : ℝ=>P.eval t z.2) 0 (1:ℝ)
    let b : E := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) θ z.2 a
    let i := R.label j
    let m := c30rTod5TrueCapPhaseSpeed (B₀.kind i) (B₀.timeUnits i) (B₀.scale i) (B₀.gapUnits i) Ω k (ξ z.1)
    ContMDiffOn J CutModel ∞ G U →
    (∀ q∈U,q.2∈θ.source→G q∈e.source ∧ e (G q)=L (ξ q.1,θ q.2)) →
    B₀.Y j (s,θ z.2)=Ω • b→B₀.W j (s,θ z.2)=k • b→
    let v : SpaceModel := (-m) • mfderiv J CutModel G z (0,a)
    let w := actualAxisRepack.symm ((1:ℝ),mfderiv CutModel CutModel e (G z) v)
    actualFillingPair4 (B.writtenModel j s (e (G z))) w w= -B.timeWeight j (s,e (G z)) := by
  intro C inst e J B a b i m GS read YY WW v w
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := inst
  letI : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  have eA : e∈IsManifold.maximalAtlas CutModel ∞ (ActualFillingDouble d) :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨.inr j,rfl⟩
  have zE := read z Z Zθ
  have yE : e (G z)∈(C.chart (.inr j)).target := e.map_source zE.1
  have coordinates : L.symm (e (G z))=(ξ z.1,θ z.2) := by rw [zE.2,L.symm_apply_apply]
  have vel :=
    c30rTod5_the_true_signed_band_transports_its_own_angular_velocity_without_a_radial_column
      e eA θ θS G U GS ξ ξS L read z Z Zθ a
  have wE : w=actualAxisRepack.symm ((1:ℝ),L (0,(-m) • b)) := by
    change actualAxisRepack.symm ((1:ℝ),mfderiv CutModel CutModel e (G z) ((-m) • mfderiv J CutModel G z (0,a)))=_
    rw [map_smul,vel]
    have e₀ : (-m) • L ((0:ℝ),b)=L (0,(-m) • b) := by
      rw [←L.map_smul]
      exact congrArg (fun z : ℝ×E=>L z) (Prod.ext (smul_zero _) rfl)
    exact congrArg (fun v : SpaceModel=>actualAxisRepack.symm ((1:ℝ),v)) e₀
  have Bpos := B₀.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions
    j s sS (e (G z)) yE b Ω k (by rw [coordinates]; exact YY) (by rw [coordinates]; exact WW)
  dsimp only at Bpos
  rw [coordinates] at Bpos
  rw [wE]
  exact Bpos.2.1

end ActualCap
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_band_transports_its_own_angular_velocity_without_a_radial_column
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_material_band_realizes_its_own_generated_corotating_cap_direction
