import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2
import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SQUARE_PARTITION_R3
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_PARTITION_READ_R4

/-! Produce the actual finite square partition used by the
native Hilbert inverse, rather than taking its chart labels
or its square-sum law as analytic assumptions. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

omit [MeasurableSpace B] [BorelSpace B] [Nonempty B] in
theorem actualFilling_physical_atlas_produces_native_finite_square_partition
    (A : ActualSpatialMetricAtlas B) :
    ∃ N : Finset B,∃ β : N→B→ℝ,
      (∀ k,ContMDiff CutModel 𝓘(ℝ) ∞ (β k)) ∧
      (∀ k,tsupport (β k)⊆(A.chart k.val).source) ∧
      ∀ x,∑ k : N,(β k x)^2=1 := by
  classical
  obtain ⟨χ,N,H,U⟩ := actualGraph_closed_filling_finite_smooth_partition
    (fun x=>(A.chart x).source) (fun x=>(A.chart x).open_source) A.memSource
  obtain ⟨b,bH,bU⟩ := actualGraph_closed_filling_square_partition N χ (fun k hk=>(H k hk).1) U
  refine ⟨N,fun k=>b k.val,fun k=>(bH k.val k.property).1,
    fun k=>(bH k.val k.property).2.trans (H k.val k.property).2.2.1,?_⟩
  intro x
  change (∑ k : N,(b k.val x)^2)=1
  have E : (Finset.univ : Finset N)=N.attach := by ext k; simp
  rw [E]
  exact (Finset.sum_attach N (fun k : B=>(b k x)^2)).trans (bU x)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_atlas_produces_native_finite_square_partition
