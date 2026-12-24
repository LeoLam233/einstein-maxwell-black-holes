import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CLOSED_LOCAL_JET_R9
import TOD4_GRAPH_ACTUAL_BOUNDED_WEAK_TEST_CLM_R4

/-! Large Hölder spaces on one genuine compact filling atlas.
The coordinate jets are coupled to a single physical height by
actual chart evaluation. Point normalization and physical
mean normalization are imposed by closed linear functionals. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

structure ActualFillingHolderAtlas (B ι : Type*) [TopologicalSpace B] where
  chart : ι→OpenPartialHomeomorph B SpaceModel
  core : ι→Set SpaceModel
  core_in_target : ∀ i,core i⊆(chart i).target
  cover : ∀ x : B,∃ i,x∈(chart i).source ∧ chart i x∈interior (core i)

abbrev ActualFillingHolderOrderTwoAmbient (A : ActualFillingHolderAtlas B ι) (α : ℝ) :=
  (B→ᵇℝ)×(∀ i,ActualFillingClosedHolderJet (A.core i) α)

abbrev ActualFillingHolderOrderZeroAmbient (A : ActualFillingHolderAtlas B ι) (α : ℝ) :=
  (B→ᵇℝ)×(∀ i,actualGraphHolderSubmodule (A.core i) α)

abbrev ActualFillingHolderBaseTest (A : ActualFillingHolderAtlas B ι) :=
  (Σ i : ι,A.core i) ⊕ Unit

def actualFillingHolderAtlasOrderTwoTest (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B) :
    ActualFillingHolderBaseTest A→ActualFillingHolderOrderTwoAmbient A α→L[ℝ]ℝ
  | Sum.inl p => actualFillingTopologicalDifference
    ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) ((A.chart p.1).symm p.2.val)).comp
       (ContinuousLinearMap.fst ℝ _ _))
    ((actualFillingHolderEvalCLM α p.2).comp
      ((actualFillingLocalHolderSlot (A.core p.1) α).comp
      ((actualFillingTopologicalTestKernel (actualFillingLocalHolderOrderTests (S:=A.core p.1) α)).subtypeL.comp
      ((ContinuousLinearMap.proj p.1 : (∀ k,ActualFillingClosedHolderJet (A.core k) α)→L[ℝ]
        ActualFillingClosedHolderJet (A.core p.1) α).comp (ContinuousLinearMap.snd ℝ _ _)))))
  | Sum.inr _ => (BoundedContinuousFunction.evalCLM (𝕜:=ℝ) x).comp
      (ContinuousLinearMap.fst ℝ _ _)

def actualFillingHolderAtlasOrderZeroTest (A : ActualFillingHolderAtlas B ι) (α : ℝ)
    (mean : (B→ᵇℝ)→L[ℝ]ℝ) :
    ActualFillingHolderBaseTest A→ActualFillingHolderOrderZeroAmbient A α→L[ℝ]ℝ
  | Sum.inl p => actualFillingTopologicalDifference
    ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) ((A.chart p.1).symm p.2.val)).comp
      (ContinuousLinearMap.fst ℝ _ _))
    ((actualFillingHolderEvalCLM α p.2).comp
      ((ContinuousLinearMap.proj p.1 : (∀ k,actualGraphHolderSubmodule (A.core k) α)→L[ℝ]
        actualGraphHolderSubmodule (A.core p.1) α).comp (ContinuousLinearMap.snd ℝ _ _)))
  | Sum.inr _ => mean.comp (ContinuousLinearMap.fst ℝ _ _)

abbrev ActualFillingNormalizedHolderDomain (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B) :=
  actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderTwoTest A α x)

abbrev ActualFillingNormalizedHolderRange (A : ActualFillingHolderAtlas B ι) (α : ℝ)
    (mean : (B→ᵇℝ)→L[ℝ]ℝ) :=
  actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderZeroTest A α mean)

theorem actualFilling_holder_domain_same_physical_reads
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B)
    (u : ActualFillingNormalizedHolderDomain A α x) :
    u.val.1 x=0 ∧
      ∀ (i : ι) (y : A.core i),
        u.val.1 ((A.chart i).symm y.val)=((u.val.2 i).val.1).val.1 y := by
  refine ⟨u.property (.inr ()),?_⟩
  intro i y
  exact sub_eq_zero.mp (u.property (.inl ⟨i,y⟩))

theorem actualFilling_holder_range_same_physical_reads
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (mean : (B→ᵇℝ)→L[ℝ]ℝ)
    (f : ActualFillingNormalizedHolderRange A α mean) :
    mean f.val.1=0 ∧
      ∀ (i : ι) (y : A.core i),f.val.1 ((A.chart i).symm y.val)=(f.val.2 i).val.1 y := by
  refine ⟨f.property (.inr ()),?_⟩
  intro i y
  exact sub_eq_zero.mp (f.property (.inl ⟨i,y⟩))

variable [MeasurableSpace B] [BorelSpace B]

def actualFillingHolderSamePhysicalMean (μ : Measure B) [IsFiniteMeasure μ] :
    (B→ᵇℝ)→L[ℝ]ℝ :=
  actualGraph_bounded_test_pair_CLM μ (fun _=>1) (integrable_const 1)

theorem actualFilling_holder_range_reads_true_physical_mean
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (μ : Measure B) [IsFiniteMeasure μ]
    (f : ActualFillingNormalizedHolderRange A α (actualFillingHolderSamePhysicalMean μ)) :
    (∫ x,f.val.1 x ∂μ)=0 := by
  have E := (actualFilling_holder_range_same_physical_reads A α
    (actualFillingHolderSamePhysicalMean μ) f).1
  change actualGraph_bounded_test_pair_CLM μ (fun _=>1) (integrable_const 1) f.val.1=0 at E
  simpa only [actualGraph_bounded_test_pair_CLM_eval,one_mul] using E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_holder_domain_same_physical_reads
#print axioms EMClassification.Tod4.actualFilling_holder_range_reads_true_physical_mean
