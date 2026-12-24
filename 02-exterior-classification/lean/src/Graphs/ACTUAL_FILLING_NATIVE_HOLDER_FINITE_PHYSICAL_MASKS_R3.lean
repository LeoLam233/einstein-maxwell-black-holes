import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_BOX_ATLAS_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_MASK_SECOND_BUFFER_R3

/-! The actual finite Hölder atlas supplies genuine masks on
B, supported strictly within the written cores. A second
smooth mask keeps every mollified load inside the same true
physical chart, without changing the original partition term. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [SecondCountableTopology B] [IsManifold CutModel ∞ B] [CompactSpace B]

structure ActualFillingPhysicalHolderMasks (H : ActualFillingHolderAtlas B ι) (N : Finset B) where
  label : N→ι
  first : N→B→ℝ
  second : N→B→ℝ
  firstSmooth : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (first j)
  firstCompact : ∀ j,HasCompactSupport (first j)
  firstCore : ∀ j,tsupport (first j)⊆
    (H.chart (label j)).source∩(H.chart (label j)) ⁻¹' interior (H.core (label j))
  secondSmooth : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (second j)
  secondSource : ∀ j,tsupport (second j)⊆(H.chart (label j)).source
  secondOne : ∀ j x,x∈tsupport (first j)→second j x=1
  secondRange : ∀ j x, second j x∈Icc (0:ℝ) 1
  one : ∀ x,∑ j : N,first j x=1

theorem actualFilling_true_finite_Holder_cores_supply_physical_masks
    (H : ActualFillingHolderAtlas B ι) :
    ∃ N : Finset B,Nonempty (ActualFillingPhysicalHolderMasks H N) := by
  classical
  choose i hi yi using H.cover
  let O := fun x=>(H.chart (i x)).source∩(H.chart (i x)) ⁻¹' interior (H.core (i x))
  have Oopen (x : B) : IsOpen (O x) :=
    (H.chart (i x)).continuousOn.isOpen_inter_preimage (H.chart (i x)).open_source isOpen_interior
  obtain ⟨χ,N,Q,E⟩ := actualGraph_closed_filling_finite_smooth_partition O Oopen (fun x=>⟨hi x,yi x⟩)
  have buffered (j : N) :=
    actualFilling_compact_mask_has_second_smooth_buffer (tsupport (χ j.val))
      (H.chart (i j.val)).source (Q j.val j.property).2.1 (H.chart (i j.val)).open_source
      ((Q j.val j.property).2.2.1.trans inter_subset_left)
  choose η cη _k ηS η1 ηR using buffered
  refine ⟨N,⟨⟨fun j=>i j.val,fun j=>χ j.val,η,fun j=>(Q j.val j.property).1,
    fun j=>(Q j.val j.property).2.1,fun j=>(Q j.val j.property).2.2.1,cη,ηS,η1,ηR,?_⟩⟩⟩
  intro x
  change ∑ j∈N.attach,χ j.val x=1
  exact (Finset.sum_attach N (fun j : B=>χ j x)).trans (E x)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_finite_Holder_cores_supply_physical_masks