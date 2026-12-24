import C30RTod5TheSameActualOldFilledCausalPathsPayItsEntireMaximalShiftR5
import C30RTod5OneTrueSharpFillingAtOneProducesItsIdenticalOldADMHomotopyR2
import C30RTod5TheActualOldMaximalHeightIsTheSamePositiveParameterSeedOnEveryOriginalFilledChartR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [PseudoMetricSpace B] [ChartedSpace SpaceModel B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- On one actual closed sharp filling, the true physical tensor at
one generates the old auxiliary ADM shift. The original compact
causal carrier and its two actual copies, bridge and cap paths
then produce one normalized old maximal graph. Its very same
height, not a second solution, is the seed of the sharp continuation.
The spatial atlas, actual cutoff and normal defining function
are unchanged at this join. -/
theorem c30rTod5_one_actual_compact_sharp_filling_produces_its_own_old_maximal_height_and_identical_sharp_seed
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) {I : Type*} [Fintype I] (Y : I→Type*) :
    ∃ (a b : ℝ) (L : Set M), IsCompact L ∧ L⊆H.outside ∧
      ∀ (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
        (F : C30RTod5ActualSameFillingSharpFamily A)
        (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
        (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
        (time : ∀ p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
        (lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ u v,actualFillingPair4 (F.G 1 p y) u v=graphMinkowskiPair (J u) (J v))
        (x₀ x₁ : B),
      ∃ D : ActualFillingNativeADMAtlas A,
        (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y) ∧
        let α := c30rTod5ActualIntrinsicOldADMLapse A D
        let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
        let Z := c30rTod5ActualIntrinsicOldADMShift A D
        ∀ (P₀ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₀)
          (P₁ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₁)
          (bridge : C30RLead14PhysicalOuterJoinLine α h Z x₀ x₁)
          (bands : ∀ i,C30RLead14FilledPhysicalBand α h Z (Y i)),
          let J := ((fun q : H.outside=>P₀.q q.val) '' K)∪((fun q : H.outside=>P₁.q q.val) '' K)
          (∀ (i : I) (p : Y i) (θ : ℝ),(bands i).point p (θ,0)∈J) →
          (∀ y,y∈J ∨ ∃ (i : I) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ (bands i).point p (θ,r)=y) →
          ∃ u : B→ᵇℝ,ContMDiff CutModel RModel ∞ (u:B→ℝ) ∧ u x₀=0 ∧
            D.pressureAdmissible 1 u ∧ actualFillingCompactADMPhysicalResidual A D 1 u=0 ∧
            C30RTod5ActualNormalizedSharpZero F x₀ 1 u := by
  obtain ⟨a,b,L,LC,Lo,old⟩ :=
    c30rTod5_one_original_causal_core_and_the_true_physical_filling_geometry_produce_their_own_full_old_maximal_shift
      (B:=B) H z hz K KC Y
  refine ⟨a,b,L,LC,Lo,?_⟩
  intro A inst F he hq time lor x₀ x₁
  letI : IsFiniteMeasure A.volume := inst
  obtain ⟨D,_,same,temporal,cross,frames⟩ :=
    c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
      A F time lor
  refine ⟨D,same,?_⟩
  intro α h Z P₀ P₁ bridge bands J attached cover
  have R : C30RLead14SmoothActualFilledMaximalHeight A D x₀ 1 :=
    old A D he hq frames temporal cross x₀ x₁ P₀ P₁ bridge bands attached cover 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,sm,zero,P,E⟩ := R
  refine ⟨u,sm,zero,P,E,?_⟩
  exact c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
    A D F x₀ u he sm zero P E (fun p y _=>(same p y).symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_actual_compact_sharp_filling_produces_its_own_old_maximal_height_and_identical_sharp_seed