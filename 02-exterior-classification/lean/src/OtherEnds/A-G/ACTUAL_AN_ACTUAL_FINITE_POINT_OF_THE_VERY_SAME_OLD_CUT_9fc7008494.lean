import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_COFINAL_CORE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The neighbourhoods at infinity are the *native* outer caps, in a compact
space. This compactification criterion has no reference to the DOC or horizons. -/
theorem actual_original_finite_point_compactification_removes_its_own_open_caps_into_a_compact_native_remainder
    {X Y I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (e:X→Y) (he:Topology.IsEmbedding e) (i:I→Y) (U:I→Set X)
    (hcover:∀ y:Y,y∈range e ∨ y∈range i) (sep:Disjoint (range e) (range i))
    (hcap:∀ a:I,IsOpen ((e '' U a)∪{i a})):IsCompact ((⋃ a,U a)ᶜ:Set X):=by
  let caps:=⋃ a:I,(e '' U a)∪{i a}
  have op:IsOpen caps:=isOpen_iUnion hcap
  have eq:e '' ((⋃ a,U a)ᶜ:Set X)=capsᶜ:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ hy
      obtain ⟨j,hj⟩:=mem_iUnion.mp hy
      rcases hj with ⟨u,hu,hux⟩|hj
      · exact hx (mem_iUnion.mpr ⟨j,he.injective hux ▸ hu⟩)
      · have hj':e x=i j:=hj
        exact Set.disjoint_left.mp sep ⟨x,rfl⟩ ⟨j,hj'.symm⟩
    · intro h
      rcases hcover y with ⟨x,rfl⟩|⟨j,rfl⟩
      · refine ⟨x,?_,rfl⟩
        intro hx
        obtain ⟨a,ha⟩:=mem_iUnion.mp hx
        exact h (mem_iUnion.mpr ⟨a,Or.inl ⟨x,ha,rfl⟩⟩)
      · exact (h (mem_iUnion.mpr ⟨j,Or.inr rfl⟩)).elim
  exact he.isCompact_iff.mpr (eq.symm ▸ op.isClosed_compl.isCompact)

theorem ClassificationInput.a_genuine_finite_marked_compactification_of_the_old_cut_pays_its_exact_original_cofinal_core
    (H:ClassificationInput (M:=M) (S:=S)) {Y:Type*} [TopologicalSpace Y] [CompactSpace Y]
    (e:(closure (range H.cut.inclusion))→Y) (he:Topology.IsEmbedding e)
    (i:Fin H.endCount→Y) (cover:∀ y:Y,y∈range e ∨ y∈range i)
    (sep:Disjoint (range e) (range i))
    (r:Fin H.endCount→ℝ) (hr:∀ j,(H.finiteEnds j).R₀<r j)
    (caps:∀ j,IsOpen ((e '' ((Subtype.val) ⁻¹' endTail (H.finiteEnds j).ι (r j))) ∪ {i j})):
    H.OriginalMarkedCofinalCore:=by
  let C:=closure (range H.cut.inclusion)
  let U:=fun j:Fin H.endCount=>(Subtype.val:C→M) ⁻¹' endTail (H.finiteEnds j).ι (r j)
  have comp:=actual_original_finite_point_compactification_removes_its_own_open_caps_into_a_compact_native_remainder e he i U cover sep caps
  have eq:(Subtype.val:C→M) '' ((⋃ j,U j)ᶜ:Set C)=C \ ⋃ j,endTail (H.finiteEnds j).ι (r j):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.property,?_⟩
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.mp h
      exact hx (mem_iUnion.mpr ⟨j,hj⟩)
    · rintro ⟨hy,ht⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.mp h
      exact ht (mem_iUnion.mpr ⟨j,hj⟩)
  exact ⟨r,hr,eq ▸ comp.image continuous_subtype_val⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_genuine_finite_marked_compactification_of_the_old_cut_pays_its_exact_original_cofinal_core
