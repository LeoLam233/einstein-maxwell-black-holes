import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10

/-! The smooth points of the closed variational graph are exactly
the original smooth mean-zero heights together with their measured
weighted physical chart derivatives on a single L² volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B]
  [CompactSpace B] [Fintype ι]

omit [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B] in
theorem actualFilling_compact_continuous_memLp
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure B) [IsFiniteMeasure μ] (w : B→F) (C : Continuous w) :
    MemLp w 2 μ := by
  obtain ⟨b,h⟩ := isCompact_univ.exists_bound_of_continuousOn C.continuousOn
  exact MemLp.of_bound C.measurable.aestronglyMeasurable b (Eventually.of_forall (fun x=>h x (mem_univ x)))

omit [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B] in
theorem actualFilling_weightedGradient_add
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (u v : B→ℝ)
    (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v) :
    actualFillingWeightedGradient e β (u+v)=
      actualFillingWeightedGradient e β u+actualFillingWeightedGradient e β v := by
  funext x
  apply PiLp.ext
  rintro ⟨k,i⟩
  change β k x*actualFillingChartGradient (e k) (u+v) x i=
    β k x*actualFillingChartGradient (e k) u x i+β k x*actualFillingChartGradient (e k) v x i
  rw [actualFilling_chartGradient_add (e k) (he k) u v U V,mul_add]

omit [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B] in
theorem actualFilling_weightedGradient_smul
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (r : ℝ) :
    actualFillingWeightedGradient e β (r • u)=r • actualFillingWeightedGradient e β u := by
  funext x
  apply PiLp.ext
  rintro ⟨k,i⟩
  change β k x*actualFillingChartGradient (e k) (r • u) x i=
    r*(β k x*actualFillingChartGradient (e k) u x i)
  rw [actualFilling_chartGradient_smul (e k) (he k) u U]
  ring

def actualFillingSmoothPairLinear
    (μ : Measure B) [IsFiniteMeasure μ]
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i)) (βS : ∀ i,tsupport (β i)⊆(e i).source) :
    actualFillingSmoothMeanZeroCore μ→ₗ[ℝ]
      StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp (ActualFillingGradientSlots ι) 2 μ) := by
  let U := actualFillingSmoothMeanZeroCore μ
  let G := actualFillingWeightedGradient e β
  have uS (u : U) : ContMDiff CutModel 𝓘(ℝ) ∞ u.val := u.property.1
  have meU (u : U) : MemLp u.val 2 μ := actualFilling_compact_continuous_memLp μ _ (uS u).continuous
  have meG (u : U) : MemLp (G u.val) 2 μ := actualFilling_compact_continuous_memLp μ _
    (actualFilling_same_weightedGradient_continuous e he β βC βS u.val (uS u))
  let P := fun u : U=>WithLp.toLp 2 ((meU u).toLp u.val,(meG u).toLp (G u.val))
  refine {toFun:=P,map_add':=?_,map_smul':=?_}
  · intro u v
    dsimp only [P]
    rw [←WithLp.toLp_add]
    congr 1
    apply Prod.ext
    · exact MemLp.toLp_add (meU u) (meU v)
    · change (meG (u+v)).toLp (G (u+v).val)=(meG u).toLp (G u.val)+(meG v).toLp (G v.val)
      rw [←MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall
        (congrFun (actualFilling_weightedGradient_add e he β u.val v.val (uS u) (uS v))))
  · intro r u
    dsimp only [P]
    rw [RingHom.id_apply,←WithLp.toLp_smul]
    congr 1
    apply Prod.ext
    · exact MemLp.toLp_const_smul r (meU u)
    · change (meG (r • u)).toLp (G (r • u).val)=r • (meG u).toLp (G u.val)
      rw [←MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall
        (congrFun (actualFilling_weightedGradient_smul e he β u.val (uS u) r)))

def actualFillingNativeSmoothVariationalCore
    (μ : Measure B) [IsFiniteMeasure μ]
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i)) (βS : ∀ i,tsupport (β i)⊆(e i).source) :
    Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp (ActualFillingGradientSlots ι) 2 μ)) :=
  LinearMap.range (actualFillingSmoothPairLinear μ e he β βC βS)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingSmoothPairLinear
#print axioms EMClassification.Tod4.actualFillingNativeSmoothVariationalCore
