import TOD4_TOD5_S1_ACTUAL_SAME_ORIGINAL_SHORT_VERTICAL_CLASS_READS_BOTH_LOCAL_WEAK_HEIGHTS_IN_ONE_PHYSICAL_CLOCK_R2
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The genuine local visible height graphs glue over their own
compact transverse base, once they read the same normalized
original contact on overlaps. The resulting graph is embedded
with its actual separated labels, so it is a real compact source
for the second temporal construction. -/
theorem actualS1_true_compatible_visible_height_sections_glue_one_compact_original_labelled_graph
    {X Q ι : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Q]
    (p : X→Q) (B : Set Q) (Bc : IsCompact B)
    (U : ι→Set Q) (Uo : ∀ i,IsOpen (U i))
    (cov : B⊆⋃ i,U i) (γ : ι→Q→X)
    (γC : ∀ i,ContinuousOn (γ i) (B∩U i))
    (same : ∀ i j,∀ b∈B, b∈U i→b∈U j→γ i b=γ j b)
    (read : ∀ i,∀ b∈B,b∈U i→p (γ i b)=b) :
    ∃ G : B→X,Topology.IsClosedEmbedding G ∧ IsCompact (range G) ∧
      (∀ b,p (G b)=b.val)∧∀ i,∀ b : B,b.val∈U i→G b=γ i b.val := by
  classical
  have C (x : B) : ∃ i,x.val∈U i := mem_iUnion.mp (cov x.property)
  choose idx I using C
  let G (x : B) := γ (idx x) x.val
  have E (i : ι) (x : B) (X : x.val∈U i) : G x=γ i x.val :=
    same _ i x.val x.property (I x) X
  have F (x : B) : p (G x)=x.val := read _ x.val x.property (I x)
  have Gc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let i := idx x
    let O : Set B := Subtype.val ⁻¹' U i
    have Oo : IsOpen O := (Uo i).preimage continuous_subtype_val
    have xO : x∈O := I x
    have c : ContinuousOn (γ i∘(Subtype.val : B→Q)) O :=
      (γC i).comp continuous_subtype_val.continuousOn (fun z Z=>⟨z.property,Z⟩)
    apply (c.continuousAt (Oo.mem_nhds xO)).congr_of_eventuallyEq
    exact (Oo.eventually_mem xO).mono (fun z Z=>E i z Z)
  have Gi : Injective G := by
    intro x y H
    apply Subtype.ext
    rw [←F x,←F y,H]
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp Bc
  exact ⟨G,Gc.isClosedEmbedding Gi,isCompact_range Gc,F,E⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_compatible_visible_height_sections_glue_one_compact_original_labelled_graph



