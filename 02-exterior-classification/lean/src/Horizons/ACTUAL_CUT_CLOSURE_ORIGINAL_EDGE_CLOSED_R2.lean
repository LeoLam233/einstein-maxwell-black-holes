import DOC_ACTUAL_CUT_PROJECTION_TRANSVERSE_R2
import Mathlib.Topology.Homeomorph.Lemmas

open Set Filter Function Topology
open scoped Topology
namespace EMClassification
noncomputable section
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]

/-- An actual embedded cut with locally compact chart pockets has
closed ambient edge. The resulting neighborhood meets the closure
only in the cut itself, even if the full cut is not proper. -/
theorem horizon_actual_embedding_range_closure_locally_same
    (j : X → M) (hj : IsEmbedding j)
    (hLocal : ∀ x, ∃ V C : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact C ∧ V ⊆ C) :
    ∀ x, ∃ U : Set M, IsOpen U ∧ j x ∈ U ∧ closure (range j) ∩ U ⊆ range j := by
  intro x
  obtain ⟨V,C,hV,hx,hC,hVC⟩ := hLocal x
  obtain ⟨U,hU,hPre⟩ := hj.isInducing.isOpen_iff.mp hV
  have hjx : j x ∈ U := by
    change x ∈ j ⁻¹' U
    rw [hPre]
    exact hx
  refine ⟨U,hU,hjx,?_⟩
  rintro y ⟨hyC,hyU⟩
  have hy : y ∈ closure (range j ∩ U) := by
    apply mem_closure_iff_nhds.mpr
    intro A hA
    obtain ⟨p,hp,hR⟩ := mem_closure_iff_nhds.mp hyC (A ∩ U)
      (inter_mem hA (hU.mem_nhds hyU))
    exact ⟨p,hp.1,hR,hp.2⟩
  have hSub : range j ∩ U ⊆ j '' C := by
    rintro _ ⟨⟨w,rfl⟩,hw⟩
    have hwV : w ∈ V := by
      rw [← hPre]
      exact hw
    exact ⟨w,hVC hwV,rfl⟩
  exact image_subset_range _ _ (closure_minimal hSub (hC.image hj.continuous).isClosed hy)

theorem horizon_actual_embedding_range_edge_closed
    (j : X → M) (hj : IsEmbedding j)
    (hLocal : ∀ x, ∃ V C : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact C ∧ V ⊆ C) :
    IsClosed (closure (range j) \ range j) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  by_cases h : y ∈ closure (range j)
  · have hr : y ∈ range j := by by_contra hh; exact hy ⟨h,hh⟩
    obtain ⟨x,rfl⟩ := hr
    obtain ⟨U,hU,hx,hSub⟩ := horizon_actual_embedding_range_closure_locally_same j hj hLocal x
    refine mem_of_superset (hU.mem_nhds hx) ?_
    intro z hz hz'
    exact hz'.2 (hSub ⟨hz'.1,hz⟩)
  · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h) (fun _ hz hz' => hz hz'.1)

end
end EMClassification
#print axioms EMClassification.horizon_actual_embedding_range_closure_locally_same
#print axioms EMClassification.horizon_actual_embedding_range_edge_closed
