import TOD4_TOD5_S1_ACTUAL_THE_RAW_C30R_TRUNCATION_CONSTRUCTS_ITS_ONE_TRUE_COMPACT_LABELLED_WEAK_GRAPH_AND_KEEPS_ALL_OLD_POINTS_R7
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- A genuine compact restriction of the same original weak graph.
Points, fibers, projection and inverse maps are inherited. A label
is retained precisely when the same original short fiber belongs to
the smaller base. -/
def ActualS1RawConstructedCompactWeakGraph.trimToNativeCore
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (G : ActualS1RawConstructedCompactWeakGraph H x sides C)
    (L : Set (Quotient (actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T)))
    (LC : IsCompact L) (LW : L⊆G.W)
    (old : ∀ z : G.labels,z.val∈C→Quotient.mk (actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T) (G.i z)∈interior L) :
    ActualS1RawConstructedCompactWeakGraph H x sides C := by
  classical
  let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
  let p : G.U→Quotient T := Quotient.mk T
  let D := p '' (Subtype.val ⁻¹' ((Subtype.val : G.Q→M) ⁻¹' G.D₀))
  let Y := L∩closure D
  let Y₀ := G.W∩closure D
  let j : Y→Y₀ := fun y=>⟨y.val,⟨LW y.property.1,y.property.2⟩⟩
  let U' : Set G.labels := (p∘G.i) ⁻¹' L
  let K' : Set (ActualS1OriginalLabel H) := (Subtype.val : G.labels→ActualS1OriginalLabel H) '' U'
  let i' (k : K') : G.labels := ⟨k.val,by
    obtain ⟨z,_,q⟩ := k.property
    exact q ▸ z.property⟩
  have chosen (k : K') : i' k∈U' := by
    obtain ⟨z,h,e⟩ := k.property
    have b : i' k=z := Subtype.ext e.symm
    exact b.symm ▸ h
  let _ : T2Space (Quotient T) := G.baseT2
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp (LC.inter_right isClosed_closure)
  let _ : CompactSpace G.labels := isCompact_iff_compactSpace.mp G.labelCompact
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have G' : Continuous (G.Γ∘j) := G.ΓE.continuous.comp jC
  have jI : Injective j := by
    intro a b e
    exact Subtype.ext (congrArg (fun t : Y₀=>t.val) e)
  have KC : IsCompact K' :=
    (LC.isClosed.preimage (G.quo.continuous.comp G.labelEmbedding.continuous)).isCompact.image continuous_subtype_val
  have iC : Continuous i' := continuous_subtype_val.subtype_mk _
  have iI : Injective i' := by
    intro a b e
    exact Subtype.ext (congrArg (fun t : G.labels=>t.val) e)
  have IR : range (G.i∘i')=range (G.Γ∘j) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨q,eq⟩ : G.i (i' k)∈range G.Γ := G.labelGraph ▸ mem_range_self (i' k)
      have h : p (G.i (i' k))∈L := chosen k
      have qP : q.val=p (G.i (i' k)) := (G.Γp q).symm.trans (congrArg p eq)
      have qL : q.val∈L := qP.symm ▸ h
      exact ⟨⟨q.val,⟨qL,q.property.2⟩⟩,eq⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨k,eq⟩ : G.Γ (j q)∈range G.i := G.labelGraph.symm ▸ mem_range_self (j q)
      have kL : k∈U' := by
        change p (G.i k)∈L
        have E' : p (G.Γ (j q))=(j q).val := G.Γp (j q)
        rw [eq,E']
        exact q.property.1
      exact ⟨⟨k.val,⟨k,kL,rfl⟩⟩,eq⟩
  let _ : CompactSpace K' := isCompact_iff_compactSpace.mp KC
  refine { G with
    W := L
    Wc := LC
    Γ := G.Γ∘j
    ΓE := G'.isClosedEmbedding (G.ΓE.isEmbedding.injective.comp jI)
    ΓC := isCompact_range G'
    Γp := fun q=>G.Γp (j q)
    labels := K'
    J := G.J∘i'
    i := G.i∘i'
    labelSupport := ?_
    labelCompact := KC
    labelEmbedding := (G.labelEmbedding.continuous.comp iC).isClosedEmbedding
      (G.labelEmbedding.isEmbedding.injective.comp iI)
    labelGraph := IR
    labelRetainsOldCut := ?_
    J_is_label := fun k=>G.J_is_label (i' k)
    copied := fun k=>G.copied (i' k)
    oldNotRim := fun k h=>old (i' k) h
    trueProjection := fun k=>G.trueProjection (i' k)
    trueInverse := fun k=>G.trueInverse (i' k) }
  · rintro z ⟨k,_,rfl⟩
    exact G.labelSupport k.property
  · intro z Z
    let k : G.labels := ⟨z,G.labelRetainsOldCut Z⟩
    have kk : p (G.i k)∈L := interior_subset (old k Z)
    exact ⟨k,kk,rfl⟩
end
end EMClassification
#print axioms EMClassification.ActualS1RawConstructedCompactWeakGraph.trimToNativeCore
