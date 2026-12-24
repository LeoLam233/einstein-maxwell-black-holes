import TOD4_S1_ACTUAL_FINITE_SMOOTH_ORIGINAL_NATIVE_CUTOFF_COVER_R2
import NULL_AREA_ACTUAL_COMPACT_PARTITION

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- A finite partition supported in genuine open physical return
rooms. Each chart cutoff is smooth globally and their mass is
exactly one on an OPEN neighborhood of the whole copied compact
set. This avoids gluing a normalization that is smooth only on
a chosen original side. -/
theorem actualS1_true_compact_copy_has_finite_global_smooth_native_return_weights_and_exact_open_mass
    (G : Set M) (Gc : IsCompact G)
    (U : G→Set M) (Uo : ∀ i,IsOpen (U i)) (center : ∀ i : G,i.val∈U i) :
    ∃ (J : Finset G) (χ : G→M→ℝ) (O : Set M),
      IsOpen O ∧ G⊆O ∧
      (∀ i∈J,ContMDiff STModel 𝓘(ℝ) ∞ (χ i)∧HasCompactSupport (χ i)∧
        tsupport (χ i)⊆U i ∧ ∀ x,0≤χ i x) ∧
      ∀ x∈O,∑ i∈J,χ i x=1 := by
  classical
  choose b bS bK bU b₁ bR using fun i : G=>
    actualS1_original_spacetime_smooth_bump (U i) (Uo i) i.val (center i)
  let V (i : G) := interior {x | b i x=1}
  have cov : G⊆⋃ i : G,V i := fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,
    mem_interior_iff_mem_nhds.mpr (b₁ ⟨x,X⟩)⟩
  obtain ⟨J,Jcov⟩ := Gc.elim_finite_subcover V (fun _=>isOpen_interior) cov
  obtain ⟨χ,χR,χSum⟩ := nullArea_partition_from_bumps J b (fun i=>⟨bS i,bK i,bR i⟩)
  let O := ⋃ i∈J,V i
  refine ⟨J,χ,O,isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>isOpen_interior)),Jcov,
    fun i I=>⟨(χR i I).1,(χR i I).2.1,(χR i I).2.2.1.trans (bU i),(χR i I).2.2.2⟩,?_⟩
  intro x X
  obtain ⟨i,H⟩ := mem_iUnion.mp X
  obtain ⟨I,Y⟩ := mem_iUnion.mp H
  have b1 : b i x=1 := (show x∈{y : M | b i y=1} from interior_subset Y)
  rw [χSum,Finset.prod_eq_zero I (by rw [b1,sub_self]),sub_zero]

end
end EMClassification
#print axioms EMClassification.actualS1_true_compact_copy_has_finite_global_smooth_native_return_weights_and_exact_open_mass
