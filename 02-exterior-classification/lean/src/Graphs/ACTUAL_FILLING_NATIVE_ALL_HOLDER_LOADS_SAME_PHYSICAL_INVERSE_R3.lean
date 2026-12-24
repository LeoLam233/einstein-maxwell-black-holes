import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLOSE_SEQUENCE_SAME_LINEAR_SOLUTION_R3

/-! All genuinely Hölder loads on the same closed physical filling
are covered, with one fixed constant and the fixed original inverse. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B]
  [T2Space B] [IsManifold CutModel ∞ B]

set_option maxHeartbeats 1650000 in
theorem actualFilling_every_large_Holder_load_has_same_native_solution
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (w : B→ℝ)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w) (x₀ : B)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source) :
    ∃ C>0,∀ (f : B→ᵇℝ) (L : ℝ),0<L→(∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (J.core.core i) α L (f∘(J.core.chart i).symm)) →
      ActualNativePreparedLinearSolution A H w α J K x₀ f (C*L) := by
  obtain ⟨M,M₀,approx⟩ := actualFilling_native_prepared_cover_supplies_same_physical_Holder_load_sequences
    A H w α α₀ α₁ J he hq
  let c := J.cost
  let k := K.price
  have c₀ : 0<c := J.costPositive
  have k₀ : 0≤k := K.priceNonneg
  refine ⟨2*c*M*(1+k),by positivity,?_⟩
  intro f L L₀ f₀ fH
  obtain ⟨F,F₀,FL,FB,FH⟩ := approx f L L₀.le f₀ fH
  let P := M*L
  have P₀ : 0<P := mul_pos M₀ L₀
  let Q := c*(P+k*P)
  have Q₀ : 0≤Q := mul_nonneg c₀.le (add_nonneg P₀.le (mul_nonneg k₀ P₀.le))
  have fB (x : B) : |f x|≤L := by
    obtain ⟨i,ix,iy⟩ := J.core.cover x
    have Y := (fH i).1 (J.core.chart i x) (interior_subset iy)
    change |f ((J.core.chart i).symm (J.core.chart i x))|≤L at Y
    rwa [(J.core.chart i).left_inv ix] at Y
  have z := actualFilling_build_same_inverse_sequence_for_fixed_approximation
    A H w α J K he P L P₀ L₀.le f fB F F₀ FL FB FH
  obtain ⟨Z⟩ := z
  have W := actualFilling_close_true_prepared_sequence_with_same_native_inverse
    A H w α α₀ J K x₀ f (P+L) Q (add_nonneg P₀.le L₀.le) Q₀ Z
  have e : 2*Q=2*c*M*(1+k)*L := by dsimp only [Q,P];ring
  rwa [e] at W

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_every_large_Holder_load_has_same_native_solution