import C30RSeatSpin.OriginalPhysicalOneFixedActualComparisonBlockPaysTheSpecificObserverRoomsRequiredByTheCompactGraphLimitR2
import C30RTod5ThePhysicalPathsAndMeasuredAnglesPayTheActualCompactContinuationLimit
import C30RTod5TheSameActualCompactFillingContinuesFromOneToItsSelectedPositiveCutR5

/-! Fixed-filling part of §8.4. The relative continuation consumes
only its own two-way physically timed paths, frontier lapse prices,
and the fixed true blocks with their actual common clock and rim
measurements. The existence of a compact limit, the uniform weighted
angle price, and an arbitrary local jet germ are not premises. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology BoundedContinuousFunction ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Connect each actual compact comparison block of the very same
positive graph family to the whole fixed filling's physical
continuation; no separate moving limit or pressure germs are supplied. -/
theorem c30rTod2_the_same_fixed_original_sharp_filling_continues_to_each_positive_cut_from_its_own_paths_and_actual_comparison_blocks
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (F : C30RTod5ActualSameFillingSharpFamily A) (L : ℝ→B→ℝ)
    (δ η : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1) (η₀ : 0≤η) (small : 2*η+η^2<δ*(1+δ)^3/4)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ t∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G t p y) a b=graphMinkowskiPair (J a) (J b))
    (K V : Set B) (Kc : IsCompact K) (Kn : IsConnected K) (rim : (frontier K).Nonempty)
    (Vo : IsOpen V) (KV : K⊆V)
    (Lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢV))
    (Lp : ∀ t∈Icc δ (1:ℝ),∀ x∈K,0<L t x)
    (physical : ∀ t∈Icc δ (1:ℝ),∀ x∈K,C30RTod5TrueUnchangedComparisonRoom D Q F L t x)
    (x₀ : B) (u₁ : B→ᵇℝ) (seed : C30RTod5ActualNormalizedSharpZero F x₀ 1 u₁)
    (sphere : ∀ t∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ t u→
      ∀ x∈frontier K,
        let P := actualFillingCenteredNativePressure A (F.nativeSharp t) 0 x (u∘(A.chart x).symm)
        let N_b := (L t x)^((1:ℝ)/3)/Real.sqrt P
        |N_b-(1+t)/2|≤η ∨ |N_b|≤η)
    (a b : ℝ) (C : ∀ r∈Icc δ (1:ℝ), C30RTod5PhysicalFutureAffineColumn A F r)
    (path : ∀ r (R : r∈Icc δ (1:ℝ)),∀ x,
      C30RTod5TrueSharpFilledTimelikeChain A F r (C r R) (a,x₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F r (C r R) (0,x) (b,x₀))
    (outer : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := F.G r p y
      (C r R).v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0)
    (blocks : ∀ (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (u : ℕ→B→ᵇℝ),
      s.val<1→Tendsto t atTop (𝓝 s) →
      ∀ (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n)),
      (∀ n x,x∈K→0<c30rTod5NativeSharpContactGap F L (t n).val (u n) x) →
      let UC := fun n p=>contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
      let P := fun n=>(U n).2.2.1
      ∀ x : B,∃ R : C30RTod2ActualFixedComparisonBlockOfTheSameFilling A F s.val
        (fun n=>(t n).val) u UC P, x∈interior R.K) :
    ∀ s∈Icc δ (1:ℝ),∃ v,C30RTod5ActualNormalizedSharpZero F x₀ s v ∧
      ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s v x := by
  refine c30rTod5_one_actual_fixed_physical_filling_continues_its_real_maximal_solutions_from_one_to_the_chosen_positive_parameter_cut
    D Q A F L δ η δ₀ δ₁ η₀ small he hq joint Lor K V Kc Kn rim Vo KV Lc Lp physical x₀ u₁ seed sphere ?_
  intro s t u hs ht G
  have U (n : ℕ) : C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n) := (G n).1
  let ts : ℕ→ℝ := fun n=>(t n).val
  let UC (n : ℕ) (p : B) : ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
  let P (n : ℕ) : (F.nativeSharp (ts n)).pressureAdmissible 0 (u n) := (U n).2.2.1
  have Z (n : ℕ) : actualFillingCompactADMPhysicalResidual A (F.nativeSharp (ts n)) 0 (u n)=0 :=
    (U n).2.2.2
  let C₀ (n : ℕ) := C (t n).val (t n).property
  refine c30rTod5_the_same_true_filling_paths_and_measured_comparison_angles_pay_its_whole_compact_parameter_limit
    A F δ δ₀ δ₁ he joint Lor s t ht u x₀ U a b C₀
    (fun n x=>path (t n).val (t n).property x)
    (fun n=>outer (t n).val (t n).property) ?_
  intro p y Y
  obtain ⟨R,XR⟩ := blocks s t u hs ht U (fun n x X=>(G n).2 x X) ((A.chart p).symm y)
  exact c30rTod2_one_actual_retained_comparison_block_supplies_each_native_limit_observer_room_without_supplying_its_angle_or_limit_column
    A F s.val ts u UC P Z R p y Y XR

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_fixed_original_sharp_filling_continues_to_each_positive_cut_from_its_own_paths_and_actual_comparison_blocks
