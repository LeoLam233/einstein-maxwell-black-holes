import TOD4_TOD5_S1_ACTUAL_THE_OPEN_SPAN_OF_TRUE_TRANSVERSE_COORDINATES_INHERITS_ITS_OWN_SMOOTH_BASE_WITH_EXACT_TRANSITIONS_R3

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 1900000 in
/-- The topological compact weak graph can be built before proving
the smooth transition law of the actual short-flow charts.
Use precisely their open span in the same Hausdorff quotient:
this span is locally compact in its original topology, with each
given chart still exactly its native transverse coordinate. -/
theorem actualS1_true_open_span_of_native_short_charts_is_locally_compact_without_an_independent_smooth_transition_hypothesis
    {Q ι : Type*} [TopologicalSpace Q] [T2Space Q]
    (e : ι→OpenPartialHomeomorph Q SpaceModel)
    (O : Set Q) (OE : O=⋃ i,(e i).source) (ON : O.Nonempty) :
    ∃ f : ι→OpenPartialHomeomorph O SpaceModel,
      IsOpen O∧LocallyCompactSpace O∧
      ∀ i,(f i).source=Subtype.val ⁻¹' (e i).source ∧
        ∀ x : O,f i x=e i x.val := by
  classical
  have Oo : IsOpen O := by rw [OE]; exact isOpen_iUnion (fun i=>(e i).open_source)
  let _ : Nonempty O := ⟨⟨ON.choose,ON.choose_spec⟩⟩
  let j := Oo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O→Q)
  let f (i : ι) := j.trans (e i)
  have jV (x : O) : j x=x.val :=
    congr_fun (Oo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : O→Q)) x
  have src (i : ι) : (f i).source=Subtype.val ⁻¹' (e i).source := by
    ext x
    change x∈(j.trans (e i)).source↔x.val∈(e i).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · intro X
      have Z : j x∈(e i).source := X.2
      rwa [jV x] at Z
    · intro X
      refine ⟨mem_univ x,?_⟩
      change j x∈(e i).source
      rwa [jV x]
  have cov (x : O) : ∃ i,x∈(f i).source := by
    have X : x.val∈⋃ i,(e i).source := by rw [←OE]; exact x.property
    obtain ⟨i,I⟩ := mem_iUnion.mp X
    exact ⟨i,by rw [src]; exact I⟩
  let cs : ChartedSpace SpaceModel O :=
    { atlas := range f
      chartAt := fun x=>f (Classical.choose (cov x))
      mem_chart_source := fun x=>Classical.choose_spec (cov x)
      chart_mem_atlas := fun x=>mem_range_self (Classical.choose (cov x)) }
  let _ : ChartedSpace SpaceModel O := cs
  exact ⟨f,Oo,ChartedSpace.locallyCompactSpace SpaceModel O,fun i=>⟨src i,fun x=>congrArg (e i) (jV x)⟩⟩

/-- The genuine compact old label embedding remains closed in the
open native span that contains it, with precisely its original
projected representative. -/
theorem actualS1_compact_old_label_projection_restricts_to_the_open_true_chart_span_without_changing_its_embedding
    {B Q : Type*} [TopologicalSpace B] [TopologicalSpace Q]
    (p : B→Q) (PE : IsClosedEmbedding p) (O : Set Q) (within : ∀ x,p x∈O) :
    let q (x : B) : O := ⟨p x,within x⟩
    IsClosedEmbedding q∧(∀ x,(q x).val=p x) := by
  intro q
  have E : IsEmbedding q := by
    apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : O→Q)).of_comp_iff.mp
    exact PE.isEmbedding
  have D : range q=(Subtype.val : O→Q) ⁻¹' range p := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact mem_range_self y
    · rintro ⟨y,Y⟩
      exact ⟨y,Subtype.ext Y⟩
  exact ⟨⟨E,D.symm ▸ PE.isClosed_range.preimage continuous_subtype_val⟩,fun _=>rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_open_span_of_native_short_charts_is_locally_compact_without_an_independent_smooth_transition_hypothesis
#print axioms EMClassification.Tod4.actualS1_compact_old_label_projection_restricts_to_the_open_true_chart_span_without_changing_its_embedding
